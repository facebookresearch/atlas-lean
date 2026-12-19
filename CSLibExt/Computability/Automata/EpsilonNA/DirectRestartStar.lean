/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Data.List.ReduceOption

/-! # Direct final-to-start restarts for Kleene star -/

@[expose] public section

namespace DirectRestart

open scoped Computability

variable {α σ : Type*}

/-- **A star automaton whose fresh start has no incoming edges.**
For an epsilon-NFA $M$, adjoin one fresh state as the unique initial state, make it accepting,
and retain all old final states. From the fresh state permit only a silent entry to an old start.
Preserve all old transitions and add a direct silent edge from each old final to each old start.
No edge returns to the fresh state. Finite state sets stay finite; the construction also makes
sense with arbitrary sets of old states and initial states.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 2.6.3, Figure 2.3 and the displayed transitions, pp. 50–52, gives this
construction for a finite automaton with one old start. Here any set of old starts is allowed. -/
def build (M : εNFA α σ) : εNFA α (Option σ) where
  start := {none}
  accept := {q | q = none ∨ ∃ t ∈ M.accept, q = some t}
  step q c := {v | ∃ t, v = some t ∧ match q with
    | none => c = none ∧ t ∈ M.start
    | some s => t ∈ M.step s c ∨ c = none ∧ s ∈ M.accept ∧ t ∈ M.start}

private abbrev Old (M : εNFA α σ) (p : List (Option α)) :=
  ∃ s ∈ M.start, ∃ t ∈ M.accept, M.IsPath s t p

private def blocks (M : εNFA α σ) : Language (Option α) := {b | ∃ p, Old M p ∧ b = none :: p}

private theorem prepend {β} {L : Language β} {x y} (hx : x ∈ L) (hy : y ∈ L∗) : x ++ y ∈ L∗ := by
  obtain ⟨ys,rfl,ha⟩ := Language.mem_kstar.mp hy
  exact Language.mem_kstar.mpr ⟨x::ys,rfl,fun z hz => (List.mem_cons.mp hz).elim (· ▸ hx) (ha z)⟩

private def Pending (M : εNFA α σ) (q : Option σ) (raw : List (Option α)) : Prop := match q with
  | none => raw ∈ (blocks M)∗
  | some s => ∃ t ∈ M.accept, ∃ p tail, raw = p ++ tail ∧ M.IsPath s t p ∧ tail ∈ (blocks M)∗

private theorem sound {M : εNFA α σ} {q r} {cs} (h : (build M).IsPath q r cs) :
    r ∈ (build M).accept → Pending M q cs := by
  induction h with
  | nil r =>
    intro hr
    cases r with
    | none => exact Language.nil_mem_kstar _
    | some r =>
      have ht : r ∈ M.accept := by simpa [build] using hr
      exact ⟨r,ht,[],[],rfl,.nil _,Language.nil_mem_kstar _⟩
  | cons t s u c cs hst _ ih =>
    intro hu
    obtain ⟨z,rfl,hz⟩ := hst
    obtain ⟨a,ha,p,tail,rfl,hp,hrest⟩ := ih hu
    cases s with
    | none =>
      obtain ⟨rfl,hs⟩ := hz
      exact prepend (L := blocks M) (x := none::p) ⟨p,⟨z,hs,a,ha,hp⟩,rfl⟩ hrest
    | some s =>
      rcases hz with he | ⟨rfl,hfinal,hstart⟩
      · exact ⟨a,ha,c::p,tail,rfl,.cons _ _ _ _ _ he hp,hrest⟩
      · exact ⟨s,hfinal,[],_,rfl,.nil _,
          prepend (L := blocks M) (x := none::p) ⟨p,⟨z,hstart,a,ha,hp⟩,rfl⟩ hrest⟩

private theorem lift_path {M : εNFA α σ} {s t} {p} (hp : M.IsPath s t p) :
    (build M).IsPath (some s) (some t) p := by
  induction hp with
  | nil => exact .nil _
  | cons t s u c p he _ ih => exact .cons _ _ _ _ _ ⟨t,rfl,Or.inl he⟩ ih

private theorem complete (M : εNFA α σ) (bs : List (List (Option α))) (hb : ∀ b ∈ bs, b ∈ blocks M)
    (q : Option σ) (hq : q ∈ (build M).accept) :
    ∃ r ∈ (build M).accept, (build M).IsPath q r bs.flatten := by
  induction bs generalizing q with
  | nil => exact ⟨q,hq,.nil _⟩
  | cons b bs ih =>
    obtain ⟨p,⟨s,hs,t,ht,hpath⟩,rfl⟩ := hb b List.mem_cons_self
    have hfinal : some t ∈ (build M).accept := Or.inr ⟨t,ht,rfl⟩
    obtain ⟨r,hr,htail⟩ := ih (fun b' hb' => hb _ (List.mem_cons_of_mem _ hb')) _ hfinal
    refine ⟨r,hr,.cons (some s) q r none _ ?_ ?_⟩
    · refine ⟨s,rfl,?_⟩
      rcases hq with rfl | ⟨u,hu,rfl⟩
      · exact ⟨rfl,hs⟩
      · exact Or.inr ⟨rfl,hu,hs⟩
    · exact (build M).isPath_append.mpr ⟨some t,lift_path hpath,htail⟩

/-- **Exact factorization of accepting label traces before erasing silent moves.**
A sequence of optional input labels carries the fresh start to a final state exactly when it
is a concatenation of blocks. Each block is one silent label followed by a full label trace of
an accepting path of the original automaton. Zero blocks are permitted. Original paths may
have silent edges of their own, and the factorization need not be unique. In particular, for
chosen original runs there is no extra silent exit after the last block.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, proof of Theorem 2.6.3, Figure 2.3 and transition table, pp. 51–52. The table
retains old finals and restarts directly. The trace characterization states its effect before
removing silent edges; the source's theorem itself concerns accepted words. -/
theorem trace_iff (M : εNFA α σ) (cs : List (Option α)) :
    (∃ r ∈ (build M).accept, (build M).IsPath none r cs) ↔
      ∃ paths : List (List (Option α)), cs = (paths.map (none :: ·)).flatten ∧
        ∀ p ∈ paths, ∃ s ∈ M.start, ∃ t ∈ M.accept, M.IsPath s t p := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨bs,rfl,hb⟩ := Language.mem_kstar.mp (sound h hr)
    clear h
    induction bs with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons b bs ih =>
      obtain ⟨p,hp,rfl⟩ := hb b List.mem_cons_self
      obtain ⟨ps,hps,hps'⟩ := ih (fun z hz => hb z (List.mem_cons_of_mem _ hz))
      exact ⟨p::ps,by simp [hps],fun x hx => (List.mem_cons.mp hx).elim (· ▸ hp) (hps' x)⟩
  · rintro ⟨ps,rfl,hp⟩
    apply complete M _ _ none (Or.inl rfl)
    intro b hb
    obtain ⟨p,hin,rfl⟩ := List.mem_map.mp hb
    exact ⟨p,hp p hin,rfl⟩

private theorem erase_blocks (ps : List (List (Option α))) :
    ((ps.map (none :: ·)).flatten).reduceOption = (ps.map List.reduceOption).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,List.flatten_cons,List.reduceOption_append,
      List.reduceOption_cons_of_none,ih]

/-- **Language of the direct-restart star construction.**
For any epsilon-NFA, keeping its old finals, adding direct silent restarts to old starts and
adjoining a fresh accepting start recognizes exactly the Kleene star of the old language.
This includes nullable languages and empty sets of old starts or finals; the empty word is
always accepted by the fresh start. With finite old states this is a finite automaton using
just one additional state.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 2.6.3, pp. 50–52, proves regular-language closure using the displayed
direct-restart table. Here the equality is for that particular machine in native epsilon-NFA
semantics, including nondeterministic sets of initial states. -/
theorem accepts_eq (M : εNFA α σ) : (build M).accepts = M.accepts∗ := by
  ext w
  rw [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨q,r,cs,hq,hr,rfl,hpath⟩
    obtain rfl : q = none := hq
    obtain ⟨ps,rfl,hps⟩ := (trace_iff M cs).mp ⟨r,hr,hpath⟩
    rw [erase_blocks]
    refine Language.mem_kstar.mpr ⟨ps.map List.reduceOption,rfl,?_⟩
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    obtain ⟨s,hs,t,ht,h⟩ := hps p hp
    exact (M.mem_accepts_iff_exists_path).mpr ⟨s,t,p,hs,ht,rfl,h⟩
  · intro hw
    obtain ⟨ws,rfl,hws⟩ := Language.mem_kstar.mp hw
    suffices H : ∃ ps : List (List (Option α)), ps.map List.reduceOption = ws ∧
        ∀ p ∈ ps, Old M p by
      obtain ⟨ps,hps,hp⟩ := H
      obtain ⟨r,hr,h⟩ := (trace_iff M _).mpr ⟨ps,rfl,hp⟩
      exact ⟨none,r,_,rfl,hr,by rw [erase_blocks,hps],h⟩
    clear hw
    induction ws with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons w ws ih =>
      obtain ⟨s,t,p,hs,ht,he,hpath⟩ := M.mem_accepts_iff_exists_path.mp (hws w List.mem_cons_self)
      obtain ⟨ps,hps,hp⟩ := ih (fun z hz => hws z (List.mem_cons_of_mem _ hz))
      exact ⟨p::ps,by simp [he,hps],fun x hx =>
        (List.mem_cons.mp hx).elim (· ▸ ⟨s,hs,t,ht,hpath⟩) (hp x)⟩

/-- **A nonempty trace cannot return to the added initial state.**
In the direct-restart construction, a path to the fresh state exists only as its own empty
path. Thus the acceptance of every nonempty trace must use an old final state, even for a
trace consisting entirely of silent steps. This concerns labels before silent moves are erased.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Figure 2.3 and transition table in the proof of Theorem 2.6.3, pp. 51–52,
give the new start no predecessors: the restart target is an old start. The path statement
is verified here and distinguishes this construction from a returning-hub variant. -/
theorem to_fresh_iff (M : εNFA α σ) (q : Option σ) (cs : List (Option α)) :
    (build M).IsPath q none cs ↔ q = none ∧ cs = [] := by
  constructor
  · intro h
    have H {s t} {p} (hp : (build M).IsPath s t p) : t = none → s = none ∧ p = [] := by
      induction hp with
      | nil => intro he; exact ⟨he,rfl⟩
      | cons t s u c p hs _ ih =>
        intro he
        obtain ⟨rfl,_⟩ := ih he
        obtain ⟨z,hz,_⟩ := hs
        contradiction
    exact H h rfl
  · rintro ⟨rfl,rfl⟩; exact .nil _

end DirectRestart
