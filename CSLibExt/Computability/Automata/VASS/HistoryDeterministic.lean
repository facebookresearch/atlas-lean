/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.VASS.Basic

/-!
# History-deterministic vector addition systems

A vector addition system with states is history-deterministic when its nondeterminism can be
resolved on the fly: a resolver chooses each transition from the run so far and the next letter
only, and the runs it builds accept every word of the language.

## Main definitions

* `Cslib.Automata.VASS.Resolver`: resolvers. On a finite run and a next letter, a resolver returns
  a transition labelled by that letter that can be taken from the last configuration, whenever
  there is one, and `none` otherwise.
* `VASS.Resolver.run`: the run that a resolver determines on a word, if it is never left without a
  transition.
* `VASS.IsHistoryDeterministic`, `VASS.IsHDRecognizable`: history-deterministic VASS, and the
  languages they recognize.

## Main results

* `VASS.Resolver.mTr_of_run_eq_some`, `VASS.Resolver.run_eq_none_iff`: on each word, a resolver
  determines either a run reading it, or nothing, and it determines nothing exactly when it is left
  at some letter without a transition.
* `VASS.IsDeterministic.isHistoryDeterministic`: every deterministic VASS is
  history-deterministic.

## Implementation notes

The source defines a resolver as a total function returning a transition. Such a function does
not exist for a VASS with a run ending in a configuration from which no transition labelled by
some letter can be taken; a deterministic VASS without transitions over a nonempty alphabet is
one.
A resolver here returns `none` exactly in that case, so every VASS has one, and the run it
determines on a word is `none` exactly when it is left without a transition
(`VASS.Resolver.run_eq_none_iff`).

A resolver receives a finite run as its first configuration and its list of transitions, which
determine its other configurations. It only returns transitions labelled by letters, so the runs
it determines take no $\varepsilon$-transitions.

## References

* S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
  *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18,
  2023, doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector
  addition systems, coverability and reachability semantics, determinism and
  history-determinism via resolvers) and Section 3.3 (deterministic VASS are
  history-deterministic), with the numbering of that version.
-/

@[expose] public section

namespace Cslib.Automata.VASS

variable {Symbol State : Type*} [Finite Symbol] [Finite State] {k : ℕ}

/-- **Resolver of a VASS.** A resolver $r$ of a $k$-VASS $\mathcal{A}$ is a function that, given a
finite run $\rho = c_0 \xrightarrow{t_1} \cdots \xrightarrow{t_n} c_n$ of $\mathcal{A}$ and a next
letter $a \in \Sigma$, returns a transition $r(\rho, a) = t$ labelled $a$ that can be taken from
the last configuration ($c_n \xrightarrow{t} c$ for some configuration $c$) whenever some
transition labelled $a$ can be taken from $c_n$, and returns no transition (`none`) otherwise.
The run $\rho$ is given by its first configuration $c_0$ and its transitions $t_1, \dots, t_n$,
which determine its other configurations; on a configuration and a list of transitions that form
no run, $r$ is unconstrained.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. There a resolver always returns a transition;
returning none when no transition labelled $a$ can be taken from $c_n$ is a change made here. -/
structure Resolver (A : VASS Symbol State k) where
  /-- The transition returned on the run with first configuration `c₀` and transitions `ts`, for
  the next letter `a`, or `none`. -/
  next : Config State k → List (Transition Symbol State k) → Symbol →
    Option (Transition Symbol State k)
  /-- On a run from `c₀` with transitions `ts` ending in `c`, a returned transition is labelled
  `a` and can be taken from `c`. -/
  next_spec : ∀ {c₀ : Config State k} {ts : List (Transition Symbol State k)}
    {c : Config State k} {a : Symbol} {t : Transition Symbol State k},
    A.toLTS.MTr c₀ ts c → next c₀ ts a = some t →
      t.label = some a ∧ A.toLTS.HasOutLabel c t
  /-- On a run from `c₀` with transitions `ts` ending in `c`, a transition is returned whenever
  some transition labelled `a` can be taken from `c`. -/
  next_ne_none : ∀ {c₀ : Config State k} {ts : List (Transition Symbol State k)}
    {c : Config State k} {a : Symbol}, A.toLTS.MTr c₀ ts c →
      (∃ t : Transition Symbol State k, t.label = some a ∧ A.toLTS.HasOutLabel c t) →
        next c₀ ts a ≠ none

namespace Resolver

variable {A : VASS Symbol State k}

/-- **Run determined by a resolver.** For a resolver $r$, a configuration $c_0$ and a word
$w = a_1 \cdots a_m$, the run that $r$ determines from $c_0$ on $w$ (`r.run c₀ w`) is the list
$t_1 \cdots t_m$ of the transitions that $r$ chooses one letter at a time, each from the run so
far and the next letter: $t_i = r(c_0 \xrightarrow{t_1} \cdots \xrightarrow{t_{i-1}} c_{i-1}, a_i)$,
the value of $r$ on the first configuration $c_0$, the transitions $t_1, \dots, t_{i-1}$ and the
letter $a_i$, for $i = 1, \dots, m$. There is no such run (`none`) if $r$ returns no transition
for some $i$.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
def run (r : A.Resolver) (c₀ : Config State k) (w : List Symbol) :
    Option (List (Transition Symbol State k)) :=
  w.foldlM (fun ts a => (r.next c₀ ts a).map fun t => ts ++ [t]) []

/- A resolver determines the empty list of transitions on the empty word. -/
@[simp]
theorem run_nil (r : A.Resolver) (c₀ : Config State k) : r.run c₀ [] = some [] :=
  rfl

/- A resolver extends the list it determines one letter at a time. -/
theorem run_append_singleton (r : A.Resolver) (c₀ : Config State k) (w : List Symbol)
    (a : Symbol) :
    r.run c₀ (w ++ [a]) = (r.run c₀ w).bind fun ts => (r.next c₀ ts a).map fun t => ts ++ [t] := by
  simp [run, List.foldlM_append]

/-- **Runs determined by a resolver read their word.** Let $r$ be a resolver of a $k$-VASS
$\mathcal{A}$, $c_0$ a configuration and $w = a_1 \cdots a_m$ a word. If the run that $r$
determines from $c_0$ on $w$ is the list $t_1 \cdots t_m$ of transitions
(`r.run c₀ w = some [t₁, …, tₘ]`), then $c_0 \xrightarrow{t_1} \cdots \xrightarrow{t_m} c$ is a run
of $\mathcal{A}$ for some configuration $c$, and each $t_i$ is labelled $a_i$; in particular the
run reads $w$ and takes no $\varepsilon$-transition.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. Derived here for the resolvers of
`VASS.Resolver`. -/
theorem mTr_of_run_eq_some {r : A.Resolver} {c₀ : Config State k} {w : List Symbol}
    {ts : List (Transition Symbol State k)} (h : r.run c₀ w = some ts) :
    ∃ c : Config State k, A.toLTS.MTr c₀ ts c ∧ ts.map Transition.label = w.map some := by
  induction w using List.reverseRecOn generalizing ts with
  | nil =>
    obtain rfl : ts = [] := (Option.some_inj.mp h).symm
    exact ⟨c₀, LTS.MTr.refl, rfl⟩
  | append_singleton w a ih =>
    rw [run_append_singleton, Option.bind_eq_some_iff] at h
    obtain ⟨ts', hts', h'⟩ := h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨c, hc, hmap⟩ := ih hts'
    obtain ⟨hl, c', htr⟩ := r.next_spec hc ht
    exact ⟨c', LTS.MTr.stepR _ hc htr, by simp [hmap, hl]⟩

/- Once a resolver determines no run on a word, it determines none on any extension of it. -/
theorem run_append_eq_none {r : A.Resolver} {c₀ : Config State k} {u : List Symbol}
    (h : r.run c₀ u = none) (v : List Symbol) : r.run c₀ (u ++ v) = none := by
  rw [run] at h ⊢
  rw [List.foldlM_append, h]
  rfl

/-- **A resolver determines no run exactly where it is stuck.** Let $r$ be a resolver of a
$k$-VASS $\mathcal{A}$, $c_0$ a configuration and $w$ a word. Then $r$ determines no run from
$c_0$ on $w$ (`r.run c₀ w = none`) if and only if $w = u a v$ for words $u, v$ and a letter $a$
such that $r$ determines from $c_0$ on $u$ a list $t_1 \cdots t_n$ of transitions forming a run
$c_0 \xrightarrow{t_1} \cdots \xrightarrow{t_n} c$ of $\mathcal{A}$ from whose last configuration
$c$ no transition labelled $a$ can be taken.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. Derived here for the resolvers of
`VASS.Resolver`. -/
theorem run_eq_none_iff {r : A.Resolver} {c₀ : Config State k} {w : List Symbol} :
    r.run c₀ w = none ↔
      ∃ (u v : List Symbol) (a : Symbol) (ts : List (Transition Symbol State k))
        (c : Config State k), w = u ++ a :: v ∧ r.run c₀ u = some ts ∧ A.toLTS.MTr c₀ ts c ∧
          ∀ t : Transition Symbol State k, t.label = some a → ¬A.toLTS.HasOutLabel c t := by
  constructor
  · intro h
    induction w using List.reverseRecOn with
    | nil => exact absurd h (Option.some_ne_none _)
    | append_singleton w a ih =>
      rw [run_append_singleton] at h
      cases hw : r.run c₀ w with
      | none =>
        obtain ⟨u, v, b, ts, c, rfl, hu, hc, hstuck⟩ := ih hw
        exact ⟨u, v ++ [a], b, ts, c, by simp, hu, hc, hstuck⟩
      | some ts =>
        rw [hw, Option.bind_some, Option.map_eq_none_iff] at h
        obtain ⟨c, hc, -⟩ := mTr_of_run_eq_some hw
        exact ⟨w, [], a, ts, c, rfl, hw, hc, fun t ht hout => r.next_ne_none hc ⟨t, ht, hout⟩ h⟩
  · rintro ⟨u, v, a, ts, c, rfl, hu, hc, hstuck⟩
    have hnext : r.next c₀ ts a = none := by
      cases h : r.next c₀ ts a with
      | none => rfl
      | some t =>
        obtain ⟨hl, hout⟩ := r.next_spec hc h
        exact absurd hout (hstuck t hl)
    have hua : r.run c₀ (u ++ [a]) = none := by
      rw [run_append_singleton, hu, Option.bind_some, hnext, Option.map_none]
    simpa using run_append_eq_none hua v

end Resolver

open Classical in
/-- Every VASS has a resolver: on a run and a letter, return some transition labelled by that
letter that can be taken from the last configuration, if there is one. -/
instance instNonemptyResolver (A : VASS Symbol State k) : Nonempty A.Resolver :=
  ⟨{ next := fun c₀ ts a =>
        if h : ∃ (t : Transition Symbol State k) (c : Config State k),
            A.toLTS.MTr c₀ ts c ∧ t.label = some a ∧ A.toLTS.HasOutLabel c t then
          some h.choose
        else none
     next_spec := by
        intro c₀ ts c a t hrun hnext
        split_ifs at hnext with h
        obtain rfl := Option.some_inj.mp hnext
        obtain ⟨c', hrun', hl, hout⟩ := h.choose_spec
        rw [LTS.Deterministic.eq_of_mTr hrun hrun']
        exact ⟨hl, hout⟩
     next_ne_none := by
        intro c₀ ts c a hrun ⟨t, hl, hout⟩
        split_ifs with h
        · exact Option.some_ne_none _
        · exact absurd ⟨t, c, hrun, hl, hout⟩ h }⟩

/-- **History-deterministic VASS.** In a semantics, a $k$-VASS $\mathcal{A}$ is
history-deterministic (HD) if some resolver $r$ builds, for every word $w \in L(\mathcal{A})$, an
accepting run on $w$ from $(q_0, \mathbf{0})$: the run that $r$ determines from
$(q_0, \mathbf{0})$ on $w$ (`VASS.Resolver.run`) is a list $t_1 \cdots t_m$ of transitions with
$(q_0, \mathbf{0}) \xrightarrow{t_1} \cdots \xrightarrow{t_m} c$ for a configuration $c$ that is
final in that semantics. As a resolver only returns transitions labelled by letters, these runs
take no $\varepsilon$-transitions.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. There a resolver always returns a transition;
see `VASS.Resolver`. -/
def IsHistoryDeterministic (A : VASS Symbol State k) (sem : Semantics) : Prop :=
  ∃ r : A.Resolver, ∀ w ∈ A.language sem,
    ∃ (ts : List (Transition Symbol State k)) (c : Config State k),
      r.run A.initConfig w = some ts ∧ A.toLTS.MTr A.initConfig ts c ∧ A.IsFinal sem c

/-- **HD-VASS recognizable language.** In a semantics, a language $L$ over a finite alphabet
$\Sigma$ is HD-VASS recognizable if some history-deterministic VASS recognizes it: there are a
finite type $Q$ of states (in `Type`), a dimension $k$ and a $k$-VASS $\mathcal{A}$ with alphabet
$\Sigma$ and states $Q$ (so $k \ge 1$) that is history-deterministic in that semantics and whose
language in that semantics is $L$.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. -/
def IsHDRecognizable (sem : Semantics) (L : Language Symbol) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : VASS Symbol Q d),
    A.IsHistoryDeterministic sem ∧ A.language sem = L

/-- **A resolver of a deterministic VASS follows every run.** Let $\mathcal{A}$ be a deterministic
$k$-VASS and $r$ a resolver of $\mathcal{A}$. For every run
$c_0 \xrightarrow{t_1} \cdots \xrightarrow{t_n} c$ of $\mathcal{A}$, the run that $r$ determines
from $c_0$ on the word $w = \mathit{label}(t_1) \cdots \mathit{label}(t_n)$ that it reads is the
list $t_1 \cdots t_n$ (`r.run c₀ w = some [t₁, …, tₙ]`).

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition
systems, coverability and reachability semantics, determinism and history-determinism via
resolvers), with the numbering of that version. Derived here for the resolvers of
`VASS.Resolver`. -/
theorem IsDeterministic.run_filterMap_label {A : VASS Symbol State k} (hA : A.IsDeterministic)
    (r : A.Resolver) {c₀ c : Config State k} {ts : List (Transition Symbol State k)}
    (h : A.toLTS.MTr c₀ ts c) : r.run c₀ (ts.filterMap Transition.label) = some ts := by
  suffices key : ∀ (ts₂ ts₁ : List (Transition Symbol State k)),
      A.toLTS.MTr c₀ (ts₁ ++ ts₂) c → r.run c₀ (ts₁.filterMap Transition.label) = some ts₁ →
        r.run c₀ ((ts₁ ++ ts₂).filterMap Transition.label) = some (ts₁ ++ ts₂) from
    key ts [] h rfl
  intro ts₂
  induction ts₂ with
  | nil => simp
  | cons t ts₂ ih =>
    intro ts₁ hrun h₁
    obtain ⟨c₁, hrun₁, hrest⟩ := LTS.MTr.split hrun
    obtain ⟨c₂, htr, -⟩ := LTS.MTr.cons_iff.mp hrest
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hA.1 t htr.1)
    obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp (r.next_ne_none hrun₁ ⟨t, ha, c₂, htr⟩)
    obtain ⟨hl', c₂', htr'⟩ := r.next_spec hrun₁ ht'
    have htt' : t' = t :=
      hA.2 c₁.1 a ⟨htr'.1, htr'.2.1.symm, hl'⟩ ⟨htr.1, htr.2.1.symm, ha⟩
    have hw : (ts₁ ++ [t]).filterMap Transition.label =
        ts₁.filterMap Transition.label ++ [a] := by
      simp [ha]
    have h₂ : r.run c₀ ((ts₁ ++ [t]).filterMap Transition.label) = some (ts₁ ++ [t]) := by
      rw [hw, Resolver.run_append_singleton, h₁, Option.bind_some, ht', htt', Option.map_some]
    simpa using ih (ts₁ ++ [t]) (by simpa using hrun) h₂

/-- **Deterministic VASS are history-deterministic.** Every deterministic $k$-VASS
$\mathcal{A}$ is history-deterministic, in the coverability and in the reachability semantics.

Source: S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in
*34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 3.3, which observes that
"the deterministic VASSs comprising the finitely sequential VASS are themselves
history-deterministic", with the numbering of that version. Derived here for the resolvers of
`VASS.Resolver`. -/
theorem IsDeterministic.isHistoryDeterministic {A : VASS Symbol State k}
    (hA : A.IsDeterministic) (sem : Semantics) : A.IsHistoryDeterministic sem := by
  obtain ⟨r⟩ := (inferInstance : Nonempty A.Resolver)
  refine ⟨r, fun w hw => ?_⟩
  obtain ⟨ts, c, hts, hc, rfl⟩ := mem_language_iff.mp hw
  exact ⟨ts, c, hA.run_filterMap_label r hts, hts, hc⟩

end Cslib.Automata.VASS
