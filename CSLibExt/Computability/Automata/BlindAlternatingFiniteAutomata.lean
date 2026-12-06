/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.Language
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# Blind alternating finite automata

Certificate BAFAs and realtime private alternating finite automata, their acceptance
relations, and their languages. The equivalence is proved by a PAFA simulation using pairs
of certificate cells and a BAFA simulation using finite prefixes of blind strategy responses.

Source: H. Gökalp Demirci, M. Hirvensalo, K. Reinhardt, A. C. Cem Say and
A. Yakaryılmaz, "Alternating, private alternating, and quantum alternating
realtime automata", Logical Methods in Computer Science 15(3), paper 22 (2019),
Section 3, the two definitions of BAFAs (arXiv:1407.0334v5 numbering),
doi:10.23638/LMCS-15(3:22)2019.
-/

@[expose] public section

namespace Cslib.BlindAlternatingFiniteAutomataWanted

/-- **Blind alternating finite automaton.** A BAFA with `n` universal states, `k` input
symbols and `l` certificate symbols: a transition relation `step` sending a state, an input
symbol or end-marker and a certificate symbol or blank to a set of pairs of a next state
and a certificate-head move in `{0, 1}`, an initial state `start` and a set `accept` of
accepting states. The two end-markers are `Sum.inr 0` and `Sum.inr 1`; the certificate
blank is `none`. -/
structure BAFA (n k l : ℕ) where
  step : Fin n → (Fin k ⊕ Fin 2) → Option (Fin l) → Set (Fin n × Fin 2)
  start : Fin n
  accept : Set (Fin n)

/-- **End-marked input.** The input word between its left and right end-markers. -/
def markedInput {k : ℕ} (w : List (Fin k)) : List (Fin k ⊕ Fin 2) :=
  [Sum.inr 0] ++ w.map Sum.inl ++ [Sum.inr 1]

/-- **Universal acceptance of a BAFA from a state.** Acceptance of the rest of the
marked input from a state and a branch's certificate-head position, on a fixed
certificate tape. Every transition consumes one input symbol, including the right
end-marker, and moves the certificate head by its move. A stuck branch rejects; the
final state is checked after the marked input. -/
def acceptsFrom {n k l : ℕ} (B : BAFA n k l) (tape : ℕ → Option (Fin l)) :
    List (Fin k ⊕ Fin 2) → Fin n → ℕ → Prop
  | [], u, _ => u ∈ B.accept
  | σ :: rest, u, p =>
      (B.step u σ (tape p)).Nonempty ∧
        ∀ next ∈ B.step u σ (tape p),
          acceptsFrom B tape rest next.1 (p + next.2.val)

/-- **BAFA acceptance with a certificate.** The automaton accepts the input with a
single finite certificate shared by all universal branches, starting in its initial
state with the certificate head on the first cell; lookup beyond the certificate's
length supplies the infinite blank tail. -/
def AcceptsWithCertificate {n k l : ℕ} (B : BAFA n k l)
    (w : List (Fin k)) (c : List (Fin l)) : Prop :=
  acceptsFrom B (fun p => c[p]?) (markedInput w) B.start 0

/-- **Language of a BAFA.** The words that the automaton accepts with some finite
certificate. -/
def language {n k l : ℕ} (B : BAFA n k l) : Language (Fin k) :=
  {w | ∃ c : List (Fin l), AcceptsWithCertificate B w c}

/-- **Realtime private alternating finite automaton.** A PAFA with `n` universal
states, `m` existential states and `k` input symbols: a universal transition relation
`stepU` sending a universal state, the current existential state and an input symbol or
end-marker to a set of pairs of a next universal state and a communication; an existential
relation `stepE` giving the legal existential successors of a handed-over existential
state; an initial universal state `startU`, an initial existential state `startE` and a set
`accept` of accepting universal states. A universal successor carrying `none` makes no
communication; `some e` hands state `e` to the existential player. The two end-markers are
`Sum.inr 0` and `Sum.inr 1`. -/
structure PAFA (n m k : ℕ) where
  stepU : Fin n → Fin m → (Fin k ⊕ Fin 2) → Set (Fin n × Option (Fin m))
  stepE : Fin m → Set (Fin m)
  startU : Fin n
  startE : Fin m
  accept : Set (Fin n)

/-- **Blind PAFA.** The universal player only ever communicates the fixed initial
existential state, so the existential player observes only the communication count. -/
def PAFA.IsBlind {n m k : ℕ} (P : PAFA n m k) : Prop :=
  ∀ (u : Fin n) (e : Fin m) (σ : Fin k ⊕ Fin 2)
    (u' : Fin n) (request : Fin m),
    (u', some request) ∈ P.stepU u e σ → request = P.startE

/-- **Strategy acceptance of a PAFA from a configuration.** Acceptance after pruning
existential choices by one shared strategy.
The strategy sees only the number of previous communications and the state
handed over. No communication preserves both the current existential state
and that count. A communication selects a legal existential successor and
increments the count. Each universal step consumes one input symbol, and
stuck universal or existential branches reject. -/
def PAFA.acceptsFrom {n m k : ℕ} (P : PAFA n m k)
    (s : ℕ → Fin m → Fin m) :
    List (Fin k ⊕ Fin 2) → Fin n → Fin m → ℕ → Prop
  | [], u, _, _ => u ∈ P.accept
  | σ :: rest, u, e, t =>
      (P.stepU u e σ).Nonempty ∧
        ∀ next ∈ P.stepU u e σ,
          match next.2 with
          | none => P.acceptsFrom s rest next.1 e t
          | some request =>
              s t request ∈ P.stepE request ∧
                P.acceptsFrom s rest next.1 (s t request) (t + 1)

/-- **PAFA acceptance with a strategy.** Acceptance of the marked input under a
strategy from the initial configuration `(startU, startE)` with no previous
communications. Existential transitions occur on communication after a
universal input step; there is no initial existential transition. -/
def PAFA.AcceptsWithStrategy {n m k : ℕ} (P : PAFA n m k)
    (w : List (Fin k)) (s : ℕ → Fin m → Fin m) : Prop :=
  P.acceptsFrom s (markedInput w) P.startU P.startE 0

/-- **Language of a PAFA.** The private alternating language: the words accepted
with one strategy shared by all branches, whose responses must be legal at every
communication reached in the run. -/
def PAFA.language {n m k : ℕ} (P : PAFA n m k) : Language (Fin k) :=
  {w | ∃ s : ℕ → Fin m → Fin m, P.AcceptsWithStrategy w s}

private noncomputable def stateEquiv (n m : ℕ) := Fintype.equivFin (Fin n × Fin m)

open scoped Classical in
private noncomputable def reverseBAFA {n m k : ℕ} (P : PAFA n m k) :
    BAFA (Fintype.card (Fin n × Fin m)) k m where
  step u σ a :=
    let q := (stateEquiv n m).symm u
    let S := P.stepU q.1 q.2 σ
    if ∀ v ∈ S, match v.2 with
        | none => True
        | some r => ∃ e, a = some e ∧ e ∈ P.stepE r then
      {v | ∃ z ∈ S, match z.2 with
        | none => v = (stateEquiv n m (z.1, q.2), 0)
        | some r => ∃ e, a = some e ∧ e ∈ P.stepE r ∧
            v = (stateEquiv n m (z.1, e), 1)}
    else ∅
  start := stateEquiv n m (P.startU, P.startE)
  accept := {u | ((stateEquiv n m).symm u).1 ∈ P.accept}

private theorem reverse_to_strategy {n m k : ℕ} (P : PAFA n m k)
    (hb : P.IsBlind) (a : ℕ → Option (Fin m)) (s : ℕ → Fin m → Fin m)
    (ha : ∀ t e, a t = some e → s t P.startE = e)
    (xs : List (Fin k ⊕ Fin 2)) (u : Fin n) (e : Fin m) (t : ℕ) :
    acceptsFrom (reverseBAFA P) a xs (stateEquiv n m (u, e)) t →
      P.acceptsFrom s xs u e t := by
  classical
  induction xs generalizing u e t with
  | nil => simp [acceptsFrom, PAFA.acceptsFrom, reverseBAFA]
  | cons σ xs ih =>
      intro h
      simp only [acceptsFrom] at h
      have hg : ∀ v ∈ P.stepU u e σ, match v.2 with
          | none => True
          | some r => ∃ x, a t = some x ∧ x ∈ P.stepE r := by
        by_contra hn
        have hh := h.1
        simp only [reverseBAFA, Equiv.symm_apply_apply, ite_eq_right hn] at hh
        exact Set.not_nonempty_empty hh
      have hm (v : Fin (Fintype.card (Fin n × Fin m)) × Fin 2) :
          v ∈ (reverseBAFA P).step (stateEquiv n m (u, e)) σ (a t) ↔
            ∃ z ∈ P.stepU u e σ, match z.2 with
              | none => v = (stateEquiv n m (z.1, e), 0)
              | some r => ∃ x, a t = some x ∧ x ∈ P.stepE r ∧
                  v = (stateEquiv n m (z.1, x), 1) := by
        simp only [reverseBAFA, Equiv.symm_apply_apply, ite_eq_left hg, Set.mem_ofPred_eq]
      constructor
      · obtain ⟨v, hv⟩ := h.1
        obtain ⟨z, hz, _⟩ := (hm v).mp hv
        exact ⟨z, hz⟩
      · intro z hz
        rcases z with ⟨u', r⟩
        cases r with
        | none =>
            have hv := h.2 (stateEquiv n m (u', e), 0)
              ((hm _).mpr ⟨(u', none), hz, rfl⟩)
            exact ih u' e t (by simpa using hv)
        | some r =>
            obtain ⟨x, hx, hlegal⟩ := hg (u', some r) hz
            have hr := hb u e σ u' r hz
            have hs : s t r = x := by simpa [hr] using ha t x hx
            have hv := h.2 (stateEquiv n m (u', x), 1)
              ((hm _).mpr ⟨(u', some r), hz, x, hx, hlegal, rfl⟩)
            refine ⟨?_, ?_⟩
            · simpa [hs] using hlegal
            · simpa [hs] using ih u' x (t + 1) (by simpa using hv)

private theorem strategy_to_reverse {n m k : ℕ} (P : PAFA n m k)
    (hb : P.IsBlind) (a : ℕ → Option (Fin m)) (s : ℕ → Fin m → Fin m)
    (xs : List (Fin k ⊕ Fin 2)) (u : Fin n) (e : Fin m) (t : ℕ)
    (ha : ∀ j, t ≤ j → j < t + xs.length → a j = some (s j P.startE)) :
    P.acceptsFrom s xs u e t →
      acceptsFrom (reverseBAFA P) a xs (stateEquiv n m (u, e)) t := by
  classical
  induction xs generalizing u e t with
  | nil => simp [acceptsFrom, PAFA.acceptsFrom, reverseBAFA]
  | cons σ xs ih =>
      intro h
      simp only [PAFA.acceptsFrom] at h
      have ht : a t = some (s t P.startE) := ha t le_rfl (by simp)
      have hg : ∀ v ∈ P.stepU u e σ, match v.2 with
          | none => True
          | some r => ∃ x, a t = some x ∧ x ∈ P.stepE r := by
        rintro ⟨u', r⟩ hv
        cases r with
        | none => trivial
        | some r =>
            have hr := hb u e σ u' r hv
            exact ⟨s t r, by simpa [hr] using ht, (h.2 _ hv).1⟩
      have hm (v : Fin (Fintype.card (Fin n × Fin m)) × Fin 2) :
          v ∈ (reverseBAFA P).step (stateEquiv n m (u, e)) σ (a t) ↔
            ∃ z ∈ P.stepU u e σ, match z.2 with
              | none => v = (stateEquiv n m (z.1, e), 0)
              | some r => ∃ x, a t = some x ∧ x ∈ P.stepE r ∧
                  v = (stateEquiv n m (z.1, x), 1) := by
        simp only [reverseBAFA, Equiv.symm_apply_apply, ite_eq_left hg, Set.mem_ofPred_eq]
      constructor
      · obtain ⟨⟨u', r⟩, hv⟩ := h.1
        cases r with
        | none => exact ⟨_, (hm _).mpr ⟨(u', none), hv, rfl⟩⟩
        | some r =>
            obtain ⟨x, hx, hl⟩ := hg (u', some r) hv
            exact ⟨_, (hm _).mpr ⟨(u', some r), hv, x, hx, hl, rfl⟩⟩
      · intro v hv
        obtain ⟨⟨u', r⟩, hz, hzv⟩ := (hm v).mp hv
        cases r with
        | none =>
            subst v
            simp only [Fin.val_zero, Nat.add_zero]
            apply ih u' e t
            · intro j hj hj'
              exact ha j hj (by change j < t + (xs.length + 1); omega)
            · exact h.2 _ hz
        | some r =>
            obtain ⟨x, hx, _, rfl⟩ := hzv
            have hr := hb u e σ u' r hz
            have he : x = s t r := by
              rw [hr] at *
              exact Option.some.inj (hx.symm.trans ht)
            simp only [Fin.val_one]
            subst x
            apply ih u' (s t r) (t + 1)
            · intro j hj hj'
              exact ha j (by omega) (by change j < t + (xs.length + 1); omega)
            · exact (h.2 _ hz).2

private theorem reverse_language {n m k : ℕ} (P : PAFA n m k) (hb : P.IsBlind) :
    language (reverseBAFA P) = P.language := by
  classical
  ext w
  constructor
  · rintro ⟨c, hc⟩
    let s : ℕ → Fin m → Fin m := fun t _ => (c[t]?).getD P.startE
    refine ⟨s, reverse_to_strategy P hb (fun t => c[t]?) s ?_
      (markedInput w) P.startU P.startE 0 hc⟩
    intro t e he
    simp [s, he]
  · rintro ⟨s, hs⟩
    let c := List.ofFn (fun i : Fin (markedInput w).length => s i P.startE)
    refine ⟨c, strategy_to_reverse P hb (fun t => c[t]?) s
      (markedInput w) P.startU P.startE 0 ?_ hs⟩
    intro j _ hj
    simp only [Nat.zero_add] at hj
    simp only [c, List.getElem?_ofFn, dite_eq_left hj]

private def certificatePrefix {l : ℕ} (T : ℕ → Option (Fin l)) : ℕ → List (Fin l)
  | 0 => []
  | N + 1 => match T 0 with
    | none => []
    | some x => x :: certificatePrefix (fun j => T (j + 1)) N

private theorem certificatePrefix_get {l : ℕ} (T : ℕ → Option (Fin l))
    (N p : ℕ) (hp : p < N) (h : ∀ j < p, T j = none → T p = none) :
    (certificatePrefix T N)[p]? = T p := by
  induction N generalizing T p with
  | zero => omega
  | succ N ih =>
      cases ht : T 0 with
      | none =>
          cases p with
          | zero => simp [certificatePrefix, ht]
          | succ p => simpa [certificatePrefix, ht] using (h 0 (by omega) ht).symm
      | some x =>
          cases p with
          | zero => simp [certificatePrefix, ht]
          | succ p =>
              simp only [certificatePrefix, ht, List.getElem?_cons_succ]
              apply ih (fun j => T (j + 1)) p (by omega)
              intro j hj hj'
              exact h (j + 1) (by omega) hj'

private abbrev ForwardState (n : ℕ) := Option (Option (Fin n × Fin 2 × Bool))

private noncomputable def forwardStateEquiv (n : ℕ) := Fintype.equivFin (ForwardState n)

private noncomputable def blockEquiv (l : ℕ) :=
  Fintype.equivFin (Option (Fin l) × Option (Fin l))

private def blockRead {l : ℕ} (a : Option (Fin l) × Option (Fin l)) (r : Fin 2) :=
  if r = 0 then a.1 else a.2

private def blockValid {l : ℕ} (a : Option (Fin l) × Option (Fin l)) (b : Bool) : Prop :=
  (b = true → a.1 = none) ∧ (a.1 = none → a.2 = none)

private def moveBlock {n l : ℕ} (a : Option (Fin l) × Option (Fin l))
    (u : Fin n) (r d : Fin 2) (b : Bool) : ForwardState n × Bool :=
  if h : r.val + d.val < 2 then
    (some (some (u, ⟨r.val + d.val, h⟩, b)), false)
  else (some (some (u, 0, b || a.2.isNone)), true)

open scoped Classical in
private noncomputable def forwardStep {n k l : ℕ} (B : BAFA n k l)
    (q : ForwardState n) (a : Option (Fin l) × Option (Fin l))
    (σ : Fin k ⊕ Fin 2) : Set (ForwardState n × Bool) :=
  match q with
  | none => {(some none, true)}
  | some none =>
      if blockValid a false ∧ (B.step B.start (Sum.inr 0) a.1).Nonempty ∧
          ∀ z ∈ B.step B.start (Sum.inr 0) a.1,
            (B.step z.1 σ (blockRead a z.2)).Nonempty then
        {v | ∃ z ∈ B.step B.start (Sum.inr 0) a.1,
          ∃ z' ∈ B.step z.1 σ (blockRead a z.2), v = moveBlock a z'.1 z.2 z'.2 false}
      else ∅
  | some (some (u, r, b)) =>
      if blockValid a b then
        {v | ∃ z ∈ B.step u σ (blockRead a r), v = moveBlock a z.1 r z.2 b}
      else ∅

private noncomputable def forwardPAFA {n k l : ℕ} (B : BAFA n k l) :
    PAFA (Fintype.card (ForwardState n))
      (Fintype.card (Option (Fin l) × Option (Fin l))) k where
  stepU u e σ := {v | ∃ z ∈ forwardStep B ((forwardStateEquiv n).symm u)
      ((blockEquiv l).symm e) σ,
    v = (forwardStateEquiv n z.1, if z.2 then some (blockEquiv l (none, none)) else none)}
  stepE _ := Set.univ
  startU := forwardStateEquiv n none
  startE := blockEquiv l (none, none)
  accept := {u | ∃ u' r b, (forwardStateEquiv n).symm u = some (some (u', r, b)) ∧
    u' ∈ B.accept}

private theorem forward_blind {n k l : ℕ} (B : BAFA n k l) : (forwardPAFA B).IsBlind := by
  intro u e σ u' request h
  obtain ⟨⟨q, b⟩, _, hv⟩ := h
  cases b <;> simp_all [forwardPAFA]

private noncomputable def forwardNext {n k l : ℕ} (B : BAFA n k l)
    (s : ℕ → Fin (Fintype.card (Option (Fin l) × Option (Fin l))) →
      Fin (Fintype.card (Option (Fin l) × Option (Fin l))))
    (xs : List (Fin k ⊕ Fin 2)) (c : ℕ) (a : Option (Fin l) × Option (Fin l))
    (b : Bool) (u : Fin n) (r d : Fin 2) : Prop :=
  if h : r.val + d.val < 2 then
    (forwardPAFA B).acceptsFrom s xs
      (forwardStateEquiv n (some (some (u, ⟨r.val + d.val, h⟩, b))))
      (blockEquiv l a) c
  else (forwardPAFA B).acceptsFrom s xs
    (forwardStateEquiv n (some (some (u, 0, b || a.2.isNone))))
    (s c (forwardPAFA B).startE) (c + 1)

private theorem forward_cons {n k l : ℕ} (B : BAFA n k l)
    (s : ℕ → Fin (Fintype.card (Option (Fin l) × Option (Fin l))) →
      Fin (Fintype.card (Option (Fin l) × Option (Fin l))))
    (xs : List (Fin k ⊕ Fin 2)) (σ : Fin k ⊕ Fin 2) (c : ℕ)
    (a : Option (Fin l) × Option (Fin l)) (b : Bool) (u : Fin n) (r : Fin 2) :
    (forwardPAFA B).acceptsFrom s (σ :: xs)
      (forwardStateEquiv n (some (some (u, r, b)))) (blockEquiv l a) c ↔
      blockValid a b ∧ (B.step u σ (blockRead a r)).Nonempty ∧
        ∀ z ∈ B.step u σ (blockRead a r), forwardNext B s xs c a b z.1 r z.2 := by
  classical
  have hstep : (forwardPAFA B).stepU
      (forwardStateEquiv n (some (some (u, r, b)))) (blockEquiv l a) σ =
      {v | ∃ z ∈ (if blockValid a b then
          {z | ∃ z' ∈ B.step u σ (blockRead a r), z = moveBlock a z'.1 r z'.2 b}
        else ∅), v = (forwardStateEquiv n z.1,
          if z.2 then some (forwardPAFA B).startE else none)} := by
    simp only [forwardPAFA, Equiv.symm_apply_apply, forwardStep]
  have he (x) : (forwardPAFA B).stepE x = Set.univ := rfl
  by_cases hv : blockValid a b
  · simp only [PAFA.acceptsFrom, hstep, ite_eq_left hv, Set.mem_ofPred_eq, he]
    constructor
    · rintro ⟨⟨v, ⟨z, ⟨z', hz', _⟩, _⟩⟩, h⟩
      refine ⟨hv, ⟨z', hz'⟩, ?_⟩
      intro z' hz'
      have hh := h _ ⟨moveBlock a z'.1 r z'.2 b, ⟨z', hz', rfl⟩, rfl⟩
      by_cases hc : r.val + z'.2.val < 2
      · simpa only [moveBlock, forwardNext, dite_eq_left hc, Bool.false_eq_true, ite_false] using hh
      · simpa only [moveBlock, forwardNext, dite_eq_right hc, ite_true, Set.mem_univ,
          true_and] using hh
    · rintro ⟨_, ⟨z', hz'⟩, h⟩
      refine ⟨⟨_, moveBlock a z'.1 r z'.2 b, ⟨z', hz', rfl⟩, rfl⟩, ?_⟩
      rintro v ⟨z, ⟨z', hz', rfl⟩, rfl⟩
      by_cases hc : r.val + z'.2.val < 2
      · simpa only [moveBlock, forwardNext, dite_eq_left hc, Bool.false_eq_true, ite_false]
          using h z' hz'
      · simpa only [moveBlock, forwardNext, dite_eq_right hc, ite_true, Set.mem_univ,
          true_and] using h z' hz'
  · simp [PAFA.acceptsFrom, hstep, hv]

private def pairTape {l : ℕ} (A : ℕ → Option (Fin l) × Option (Fin l)) (p : ℕ) :=
  if p % 2 = 0 then (A (p / 2)).1 else (A (p / 2)).2

private theorem pairTape_read {l : ℕ} (A : ℕ → Option (Fin l) × Option (Fin l))
    (t : ℕ) (r : Fin 2) : pairTape A (2 * t + r.val) = blockRead (A t) r := by
  have hd : (2 * t + r.val) / 2 = t := by omega
  have hm : (2 * t + r.val) % 2 = r.val := by omega
  simp only [pairTape, hd, hm, blockRead, Fin.ext_iff, Fin.val_zero]

private theorem pairTape_prefix_read {l : ℕ} (A : ℕ → Option (Fin l) × Option (Fin l))
    (N t : ℕ) (r : Fin 2) (b : Bool) (hp : 2 * t + r.val < N)
    (hs : ∀ j < 2 * t, pairTape A j = none → b = true) (hv : blockValid (A t) b) :
    (certificatePrefix (pairTape A) N)[2 * t + r.val]? = blockRead (A t) r := by
  rw [certificatePrefix_get _ N _ hp, pairTape_read]
  intro j hj hj'
  rw [pairTape_read]
  by_cases hlt : j < 2 * t
  · have h0 := hv.1 (hs j hlt hj')
    simp [blockRead, h0, hv.2 h0]
  · have hr : r = 1 := by apply Fin.ext; omega
    have hj0 : j = 2 * t := by omega
    have h0 : (A t).1 = none := by simpa [hj0, pairTape, blockRead] using hj'
    simpa [hr, blockRead] using hv.2 h0

private theorem pairTape_seen_next {l : ℕ} (A : ℕ → Option (Fin l) × Option (Fin l))
    (t : ℕ) (b : Bool) (hs : ∀ j < 2 * t, pairTape A j = none → b = true)
    (hv : blockValid (A t) b) :
    ∀ j < 2 * (t + 1), pairTape A j = none → (b || (A t).2.isNone) = true := by
  intro j hj hj'
  by_cases hlt : j < 2 * t
  · simp [hs j hlt hj']
  · have hj0 : j = 2 * t ∨ j = 2 * t + 1 := by omega
    have h1 : (A t).2 = none := by
      rcases hj0 with rfl | rfl
      · apply hv.2
        simpa [pairTape] using hj'
      · simpa [blockRead] using (pairTape_read A t (1 : Fin 2)).symm.trans hj'
    simp [h1]

private theorem forward_normal_to_certificate {n k l : ℕ} (B : BAFA n k l)
    (s : ℕ → Fin (Fintype.card (Option (Fin l) × Option (Fin l))) →
      Fin (Fintype.card (Option (Fin l) × Option (Fin l))))
    (N : ℕ) (xs : List (Fin k ⊕ Fin 2)) (u : Fin n) (r : Fin 2) (b : Bool) (t : ℕ)
    (hbound : 2 * t + r.val + xs.length ≤ N)
    (hs : ∀ j < 2 * t,
      pairTape (fun i => (blockEquiv l).symm (s i (forwardPAFA B).startE)) j = none →
        b = true) :
    (forwardPAFA B).acceptsFrom s xs
      (forwardStateEquiv n (some (some (u, r, b)))) (s t (forwardPAFA B).startE) (t + 1) →
    acceptsFrom B (fun p =>
      (certificatePrefix (pairTape (fun i => (blockEquiv l).symm
        (s i (forwardPAFA B).startE))) N)[p]?) xs u (2 * t + r.val) := by
  classical
  let A := fun i => (blockEquiv l).symm (s i (forwardPAFA B).startE)
  induction xs generalizing u r b t with
  | nil =>
      intro h
      simp only [PAFA.acceptsFrom, forwardPAFA, Set.mem_ofPred_eq,
        Equiv.symm_apply_apply] at h
      obtain ⟨u', r', b', hq, hu⟩ := h
      have hu' : u = u' := congrArg Prod.fst (Option.some.inj (Option.some.inj hq))
      simpa only [acceptsFrom, hu'] using hu
  | cons σ xs ih =>
      intro h
      have he : s t (forwardPAFA B).startE = blockEquiv l (A t) :=
        ((blockEquiv l).apply_symm_apply _).symm
      rw [he, forward_cons] at h
      have hread := pairTape_prefix_read A N t r b
        (by simp only [List.length_cons] at hbound; omega) hs h.1
      simp only [acceptsFrom]
      rw [hread]
      refine ⟨h.2.1, ?_⟩
      rintro ⟨u', d⟩ hz
      have hn := h.2.2 (u', d) hz
      by_cases hc : r.val + d.val < 2
      · simp only [forwardNext, dite_eq_left hc] at hn
        rw [← he] at hn
        have hb' : 2 * t + (r.val + d.val) + xs.length ≤ N := by
          have hd := d.isLt
          simp only [List.length_cons] at hbound
          omega
        have hh := ih u' ⟨r.val + d.val, hc⟩ b t hb' hs hn
        simpa only [Nat.add_assoc] using hh
      · simp only [forwardNext, dite_eq_right hc] at hn
        have hsum : r.val + d.val = 2 := by omega
        have hb' : 2 * (t + 1) + (0 : Fin 2).val + xs.length ≤ N := by
          simp only [List.length_cons] at hbound
          omega
        have hh := ih u' 0 (b || (A t).2.isNone) (t + 1) hb'
          (pairTape_seen_next A t b hs h.1) hn
        have hp : 2 * (t + 1) + (0 : Fin 2).val = 2 * t + r.val + d.val := by omega
        simpa only [hp] using hh

private noncomputable def certificateStrategy {l : ℕ} (c : List (Fin l)) :
    ℕ → Fin (Fintype.card (Option (Fin l) × Option (Fin l))) →
      Fin (Fintype.card (Option (Fin l) × Option (Fin l))) :=
  fun t _ => blockEquiv l (c[2 * t]?, c[2 * t + 1]?)

private theorem forward_normal_from_certificate {n k l : ℕ} (B : BAFA n k l)
    (c : List (Fin l)) (xs : List (Fin k ⊕ Fin 2)) (u : Fin n) (r : Fin 2)
    (b : Bool) (t : ℕ) (hb : b = true → c[2 * t]? = none) :
    acceptsFrom B (fun p => c[p]?) xs u (2 * t + r.val) →
    (forwardPAFA B).acceptsFrom (certificateStrategy c) xs
      (forwardStateEquiv n (some (some (u, r, b))))
      (certificateStrategy c t (forwardPAFA B).startE) (t + 1) := by
  classical
  induction xs generalizing u r b t with
  | nil =>
      intro h
      simp only [PAFA.acceptsFrom, forwardPAFA, Equiv.symm_apply_apply, Set.mem_ofPred_eq]
      exact ⟨u, r, b, rfl, h⟩
  | cons σ xs ih =>
      intro h
      have hv : blockValid (c[2 * t]?, c[2 * t + 1]?) b := by
        refine ⟨hb, ?_⟩
        intro hn
        simp only [List.getElem?_eq_none_iff] at hn ⊢
        omega
      have hread : c[2 * t + r.val]? = blockRead (c[2 * t]?, c[2 * t + 1]?) r := by
        have hr : r = 0 ∨ r = 1 := by
          simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
          omega
        rcases hr with rfl | rfl <;> simp [blockRead]
      change (forwardPAFA B).acceptsFrom (certificateStrategy c) (σ :: xs)
        (forwardStateEquiv n (some (some (u, r, b))))
        (blockEquiv l (c[2 * t]?, c[2 * t + 1]?)) (t + 1)
      rw [forward_cons]
      simp only [acceptsFrom] at h
      rw [hread] at h
      refine ⟨hv, h.1, ?_⟩
      rintro ⟨u', d⟩ hz
      have hn := h.2 (u', d) hz
      by_cases hc : r.val + d.val < 2
      · simp only [forwardNext, dite_eq_left hc]
        apply ih u' ⟨r.val + d.val, hc⟩ b t hb
        simpa only [Nat.add_assoc] using hn
      · simp only [forwardNext, dite_eq_right hc]
        have hsum : r.val + d.val = 2 := by omega
        apply ih u' 0 (b || (c[2 * t + 1]?).isNone) (t + 1)
        · intro hh
          have hnone : c[2 * t + 1]? = none := by
            by_cases hb0 : b = true
            · have h0 := hb hb0
              simp only [List.getElem?_eq_none_iff] at h0 ⊢
              omega
            · have hf : b = false := by
                cases b with
                | false => rfl
                | true => exact (hb0 rfl).elim
              simpa [hf] using hh
          simp only [List.getElem?_eq_none_iff] at hnone ⊢
          omega
        · have hp : 2 * (t + 1) + (0 : Fin 2).val = 2 * t + r.val + d.val := by omega
          simpa only [hp] using hn

private theorem forward_pending {n k l : ℕ} (B : BAFA n k l)
    (s : ℕ → Fin (Fintype.card (Option (Fin l) × Option (Fin l))) →
      Fin (Fintype.card (Option (Fin l) × Option (Fin l))))
    (xs : List (Fin k ⊕ Fin 2)) (σ : Fin k ⊕ Fin 2) (c : ℕ)
    (a : Option (Fin l) × Option (Fin l)) :
    (forwardPAFA B).acceptsFrom s (σ :: xs)
      (forwardStateEquiv n (some none)) (blockEquiv l a) c ↔
      blockValid a false ∧ (B.step B.start (Sum.inr 0) a.1).Nonempty ∧
        ∀ z ∈ B.step B.start (Sum.inr 0) a.1,
          (B.step z.1 σ (blockRead a z.2)).Nonempty ∧
            ∀ z' ∈ B.step z.1 σ (blockRead a z.2),
              forwardNext B s xs c a false z'.1 z.2 z'.2 := by
  classical
  let G := blockValid a false ∧ (B.step B.start (Sum.inr 0) a.1).Nonempty ∧
    ∀ z ∈ B.step B.start (Sum.inr 0) a.1, (B.step z.1 σ (blockRead a z.2)).Nonempty
  have hstep : (forwardPAFA B).stepU (forwardStateEquiv n (some none)) (blockEquiv l a) σ =
      {v | ∃ z ∈ (if G then
          {z | ∃ z' ∈ B.step B.start (Sum.inr 0) a.1,
            ∃ z'' ∈ B.step z'.1 σ (blockRead a z'.2),
              z = moveBlock a z''.1 z'.2 z''.2 false}
        else ∅), v = (forwardStateEquiv n z.1,
          if z.2 then some (forwardPAFA B).startE else none)} := by
    simp only [forwardPAFA, Equiv.symm_apply_apply, forwardStep, G]
  have he (x) : (forwardPAFA B).stepE x = Set.univ := rfl
  by_cases hg : G
  · simp only [PAFA.acceptsFrom, hstep, ite_eq_left hg, Set.mem_ofPred_eq, he]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨hg.1, hg.2.1, ?_⟩
      intro z' hz'
      refine ⟨hg.2.2 z' hz', ?_⟩
      intro z'' hz''
      have hh := h _ ⟨moveBlock a z''.1 z'.2 z''.2 false,
        ⟨z', hz', z'', hz'', rfl⟩, rfl⟩
      by_cases hc : z'.2.val + z''.2.val < 2
      · simpa only [moveBlock, forwardNext, dite_eq_left hc, Bool.false_eq_true, ite_false]
          using hh
      · simpa only [moveBlock, forwardNext, dite_eq_right hc, ite_true, Set.mem_univ,
          true_and] using hh
    · rintro ⟨_, ⟨z', hz'⟩, h⟩
      obtain ⟨z'', hz''⟩ := (h z' hz').1
      refine ⟨⟨_, moveBlock a z''.1 z'.2 z''.2 false,
        ⟨z', hz', z'', hz'', rfl⟩, rfl⟩, ?_⟩
      rintro v ⟨z, ⟨z', hz', z'', hz'', rfl⟩, rfl⟩
      by_cases hc : z'.2.val + z''.2.val < 2
      · simpa only [moveBlock, forwardNext, dite_eq_left hc, Bool.false_eq_true, ite_false]
          using (h z' hz').2 z'' hz''
      · simpa only [moveBlock, forwardNext, dite_eq_right hc, ite_true, Set.mem_univ,
          true_and] using (h z' hz').2 z'' hz''
  · constructor
    · intro h
      have hh := h.1
      simp [hstep, hg] at hh
    · rintro ⟨hv, h0, h⟩
      exact (hg ⟨hv, h0, fun z hz => (h z hz).1⟩).elim

private theorem forward_initial {n k l : ℕ} (B : BAFA n k l)
    (s : ℕ → Fin (Fintype.card (Option (Fin l) × Option (Fin l))) →
      Fin (Fintype.card (Option (Fin l) × Option (Fin l)))) (w : List (Fin k)) :
    (forwardPAFA B).AcceptsWithStrategy w s ↔
      (forwardPAFA B).acceptsFrom s (w.map Sum.inl ++ [Sum.inr 1])
        (forwardStateEquiv n (some none)) (s 0 (forwardPAFA B).startE) 1 := by
  have hstep : (forwardPAFA B).stepU (forwardPAFA B).startU (forwardPAFA B).startE
      (Sum.inr 0) = {(forwardStateEquiv n (some none), some (forwardPAFA B).startE)} := by
    ext v
    simp [forwardPAFA, forwardStep]
  have he (x) : (forwardPAFA B).stepE x = Set.univ := rfl
  change (forwardPAFA B).acceptsFrom s
    (Sum.inr 0 :: (w.map Sum.inl ++ [Sum.inr 1])) (forwardPAFA B).startU
    (forwardPAFA B).startE 0 ↔ _
  simp [PAFA.acceptsFrom, hstep, he]

private theorem forward_pair_to_certificate {n k l : ℕ} (B : BAFA n k l)
    (s : ℕ → Fin (Fintype.card (Option (Fin l) × Option (Fin l))) →
      Fin (Fintype.card (Option (Fin l) × Option (Fin l))))
    (N : ℕ) (xs : List (Fin k ⊕ Fin 2)) (σ : Fin k ⊕ Fin 2) (hN : xs.length + 2 ≤ N) :
    (forwardPAFA B).acceptsFrom s (σ :: xs) (forwardStateEquiv n (some none))
      (s 0 (forwardPAFA B).startE) 1 →
    acceptsFrom B (fun p =>
      (certificatePrefix (pairTape (fun i => (blockEquiv l).symm
        (s i (forwardPAFA B).startE))) N)[p]?)
      (Sum.inr 0 :: σ :: xs) B.start 0 := by
  classical
  let A := fun i => (blockEquiv l).symm (s i (forwardPAFA B).startE)
  have he : s 0 (forwardPAFA B).startE = blockEquiv l (A 0) :=
    ((blockEquiv l).apply_symm_apply _).symm
  intro h
  rw [he, forward_pending] at h
  have hr (r : Fin 2) : (certificatePrefix (pairTape A) N)[r.val]? = blockRead (A 0) r := by
    simpa only [Nat.mul_zero, Nat.zero_add] using
      pairTape_prefix_read A N 0 r false (by omega) (by intro j hj; omega) h.1
  have h0 : (certificatePrefix (pairTape A) N)[0]? = (A 0).1 := by
    simpa [blockRead] using hr 0
  simp only [acceptsFrom, Nat.zero_add]
  rw [h0]
  refine ⟨h.2.1, ?_⟩
  rintro ⟨u', r⟩ hz
  rw [hr r]
  refine ⟨(h.2.2 (u', r) hz).1, ?_⟩
  rintro ⟨u'', d⟩ hz'
  have hn := (h.2.2 (u', r) hz).2 (u'', d) hz'
  by_cases hc : r.val + d.val < 2
  · simp only [forwardNext, dite_eq_left hc] at hn
    rw [← he] at hn
    have hh := forward_normal_to_certificate B s N xs u'' ⟨r.val + d.val, hc⟩ false 0
      (by omega) (by intro j hj; omega) hn
    simpa only [Nat.mul_zero, Nat.zero_add] using hh
  · simp only [forwardNext, dite_eq_right hc] at hn
    have hsum : r.val + d.val = 2 := by omega
    have hh := forward_normal_to_certificate B s N xs u'' 0
      (false || (A 0).2.isNone) 1 (by omega)
      (pairTape_seen_next A 0 false (by intro j hj; omega) h.1) hn
    simpa only [hsum, Nat.mul_one, Fin.val_zero, Nat.add_zero] using hh

private theorem forward_pair_from_certificate {n k l : ℕ} (B : BAFA n k l)
    (c : List (Fin l)) (xs : List (Fin k ⊕ Fin 2)) (σ : Fin k ⊕ Fin 2) :
    acceptsFrom B (fun p => c[p]?) (Sum.inr 0 :: σ :: xs) B.start 0 →
    (forwardPAFA B).acceptsFrom (certificateStrategy c) (σ :: xs)
      (forwardStateEquiv n (some none)) (certificateStrategy c 0 (forwardPAFA B).startE) 1 := by
  classical
  intro h
  change (forwardPAFA B).acceptsFrom (certificateStrategy c) (σ :: xs)
    (forwardStateEquiv n (some none)) (blockEquiv l (c[0]?, c[1]?)) 1
  rw [forward_pending]
  simp only [acceptsFrom, Nat.zero_add] at h
  have hv : blockValid (c[0]?, c[1]?) false := by
    refine ⟨by simp, ?_⟩
    intro hn
    simp only [List.getElem?_eq_none_iff] at hn ⊢
    omega
  have hr (r : Fin 2) : c[r.val]? = blockRead (c[0]?, c[1]?) r := by
    have he : r = 0 ∨ r = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases he with rfl | rfl <;> simp [blockRead]
  refine ⟨hv, h.1, ?_⟩
  rintro ⟨u', r⟩ hz
  have hzacc := h.2 (u', r) hz
  rw [hr r] at hzacc
  refine ⟨hzacc.1, ?_⟩
  rintro ⟨u'', d⟩ hz'
  have hn := hzacc.2 (u'', d) hz'
  by_cases hc : r.val + d.val < 2
  · simp only [forwardNext, dite_eq_left hc]
    have hh := forward_normal_from_certificate B c xs u'' ⟨r.val + d.val, hc⟩ false 0
      (by simp) (by simpa only [Nat.mul_zero, Nat.zero_add] using hn)
    exact hh
  · simp only [forwardNext, dite_eq_right hc]
    have hsum : r.val + d.val = 2 := by omega
    apply forward_normal_from_certificate B c xs u'' 0 (false || (c[1]?).isNone) 1
    · intro hh
      have h1 : c[1]? = none := by simpa using hh
      simp only [List.getElem?_eq_none_iff] at h1 ⊢
      omega
    · simpa only [hsum, Nat.mul_one, Fin.val_zero, Nat.add_zero] using hn

private theorem forward_language {n k l : ℕ} (B : BAFA n k l) :
    (forwardPAFA B).language = language B := by
  classical
  ext w
  obtain ⟨σ, xs, ht⟩ : ∃ σ xs, w.map Sum.inl ++ [Sum.inr (1 : Fin 2)] = σ :: xs := by
    cases w with
    | nil => exact ⟨Sum.inr 1, [], rfl⟩
    | cons a w => exact ⟨Sum.inl a, w.map Sum.inl ++ [Sum.inr 1], rfl⟩
  have hm : markedInput w = Sum.inr 0 :: σ :: xs := by simp [markedInput, ht]
  constructor
  · rintro ⟨s, hs⟩
    rw [forward_initial, ht] at hs
    refine ⟨certificatePrefix (pairTape (fun i =>
      (blockEquiv l).symm (s i (forwardPAFA B).startE))) (xs.length + 2), ?_⟩
    change acceptsFrom B _ (markedInput w) B.start 0
    rw [hm]
    exact forward_pair_to_certificate B s (xs.length + 2) xs σ le_rfl hs
  · rintro ⟨c, hc⟩
    refine ⟨certificateStrategy c, ?_⟩
    rw [forward_initial, ht]
    apply forward_pair_from_certificate B c xs σ
    simpa only [AcceptsWithCertificate, hm] using hc

/-- **BAFAs are the blind private alternating automata.** Certificate BAFAs and
realtime private alternating finite automata whose
universal part only hands over one fixed existential state recognize exactly
the same languages: every certificate BAFA has a blind PAFA recognizing its
language, and every blind PAFA has a certificate BAFA recognizing its language.
The input alphabet is unchanged; state and certificate alphabet sizes may
change. Finite sets are represented by `Fin`, and initial states ensure both
state sets are nonempty. Acceptance requires consuming the right end-marker;
stuck branches reject. In a blind PAFA the shared strategy is a sequence of
legal existential choices indexed only by communication count. Only finitely
many choices are used on any finite realtime input.

Source: H. Gökalp Demirci, M. Hirvensalo, K. Reinhardt, A. C. Cem Say and
A. Yakaryılmaz, "Alternating, private alternating, and quantum alternating
realtime automata", Logical Methods in Computer Science 15(3), paper 22 (2019),
Section 3, the two definitions of BAFAs (arXiv:1407.0334v5 numbering),
doi:10.23638/LMCS-15(3:22)2019. -/
public theorem blind_alternating_private_iff (k : ℕ) :
    (∀ (n l : ℕ) (B : BAFA n k l),
      ∃ (n' m : ℕ) (P : PAFA n' m k), P.IsBlind ∧ P.language = language B) ∧
    (∀ (n m : ℕ) (P : PAFA n m k), P.IsBlind →
      ∃ (n' l : ℕ) (B : BAFA n' k l), language B = P.language)
    := by
  constructor
  · intro n l B
    exact ⟨_, _, forwardPAFA B, forward_blind B, forward_language B⟩
  · intro n m P hb
    exact ⟨_, _, reverseBAFA P, reverse_language P hb⟩

end Cslib.BlindAlternatingFiniteAutomataWanted
