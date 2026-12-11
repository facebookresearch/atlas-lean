/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.IndividualRationality
public import MathlibExt.Combinatorics.Enumerative.PartialMatchingCount
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! # One-seat and acceptable-edge markets
Classify every assignment by individual rationality, then test the acceptable ones for blocking. -/

@[expose] public section
namespace MatchingMarketsWeeksOneTwo
open MathlibExt.GameTheory.Matching.PartialAssignment MathlibExt.Combinatorics.PartialMatchingCount
open MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)
open Finset

/-! ## Week 1 worked example: a one-seat offer -/

/-- `A : x ≻ ∅`. -/
abbrev oneSeatA : MPrefsSingle (Fin 1) (Fin 1) :=
  fun _ => rankOrder (fun o : Option (Fin 1) => o.elim 1 fun _ => 0) (by decide)

/-- `x : ∅ ≻ A`. -/
abbrev oneSeatX : WPrefsSingle (Fin 1) (Fin 1) :=
  fun _ => rankOrder (fun o : Option (Fin 1) => o.elim 0 fun _ => 1) (by decide)

abbrev oneSeatVacant : Fin 1 ≃. Fin 1 := ⟨fun _ => none, fun _ => none, by decide⟩

abbrev oneSeatMatched : Fin 1 ≃. Fin 1 := ⟨fun _ => some 0, fun _ => some 0, by decide⟩

/-- The two feasible assignments, and only these. -/
theorem oneSeat_cases (μ : Fin 1 ≃. Fin 1) : μ = oneSeatVacant ∨ μ = oneSeatMatched := by
  cases h : μ 0 with
  | none =>
    refine Or.inl (PEquiv.ext fun i => ?_)
    rw [Subsingleton.elim i 0, h]
    rfl
  | some j =>
    refine Or.inr (PEquiv.ext fun i => ?_)
    rw [Subsingleton.elim i 0, h, Subsingleton.elim j 0]
    rfl

theorem oneSeat_vacant_ne_matched : oneSeatVacant ≠ oneSeatMatched := fun h => by
  have := congrArg (fun μ : Fin 1 ≃. Fin 1 => μ 0) h
  simp at this

/-- Test values: the matched assignment is feasible but not IR (the program's inequality fails);
the empty assignment is IR and stable; the matched one is not stable. -/
theorem oneSeat_values :
    ¬ IsIR oneSeatA oneSeatX oneSeatMatched ∧ (oneSeatX 0).lt none (oneSeatMatched.symm 0) ∧
      ¬ (oneSeatA 0).lt none (oneSeatMatched 0) ∧ IsIR oneSeatA oneSeatX oneSeatVacant ∧
      IsStableSingle oneSeatA oneSeatX oneSeatVacant ∧
      ¬ IsStableSingle oneSeatA oneSeatX oneSeatMatched := by
  unfold IsIR IsStableSingle
  decide

/-! ## Exercise 1.1: two applicants, one seat -/

/-- `A : x ≻ ∅` (applicant 0) and `B : ∅ ≻ x` (applicant 1). -/
abbrev w11A : MPrefsSingle (Fin 2) (Fin 1) := fun i =>
  rankOrder (fun o : Option (Fin 1) => if i = 0 then o.elim 1 (fun _ => 0) else o.elim 0
    (fun _ => 1)) (by revert i; decide)

/-- `x : B ≻ A ≻ ∅`. -/
abbrev w11X : WPrefsSingle (Fin 2) (Fin 1) := fun _ =>
  rankOrder (fun o : Option (Fin 2) => o.elim 2 ![1, 0]) (by decide)

abbrev w11Empty : Fin 2 ≃. Fin 1 := ⟨fun _ => none, fun _ => none, by decide⟩

abbrev w11Ax : Fin 2 ≃. Fin 1 := ⟨![some 0, none], ![some 0], by decide⟩

abbrev w11Bx : Fin 2 ≃. Fin 1 := ⟨![none, some 0], ![some 1], by decide⟩

/-- The feasible assignments are exactly: nobody placed, `A–x`, `B–x`. -/
theorem w11_cases (μ : Fin 2 ≃. Fin 1) : μ = w11Empty ∨ μ = w11Ax ∨ μ = w11Bx := by
  have key : ∀ i, μ i = if μ.symm 0 = some i then some 0 else none := by
    intro i
    split_ifs with h
    · exact μ.eq_some_iff.1 h
    · cases hi : μ i with
      | none => rfl
      | some j => exact absurd (μ.eq_some_iff.2 (by rw [hi, Subsingleton.elim j 0])) h
  cases h : μ.symm 0 with
  | none => exact Or.inl (PEquiv.ext fun i => by rw [key, h]; fin_cases i <;> rfl)
  | some j =>
    fin_cases j
    · exact Or.inr (Or.inl (PEquiv.ext fun i => by rw [key, h]; fin_cases i <;> rfl))
    · exact Or.inr (Or.inr (PEquiv.ext fun i => by rw [key, h]; fin_cases i <;> rfl))

theorem w11_distinct : w11Empty ≠ w11Ax ∧ w11Empty ≠ w11Bx ∧ w11Ax ≠ w11Bx := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have := congrArg (fun μ : Fin 2 ≃. Fin 1 => (μ 0, μ 1)) h <;> simp at this

/-- **Exercise 1.1.** The empty assignment and `A–x` are IR; `B–x` is not, because B prefers the
outside option to x, although x accepts B. -/
theorem w11_ir : IsIR w11A w11X w11Empty ∧ IsIR w11A w11X w11Ax ∧ ¬ IsIR w11A w11X w11Bx ∧
    (w11A 1).lt none (w11Bx 1) ∧ ¬ (w11X 0).lt none (w11Bx.symm 0) := by
  unfold IsIR
  decide

/-! ## Exercise 1.3: one-sided acceptability is not enough -/

/-- In the worked example, the matched assignment gives the applicant an acceptable program but
is not IR. -/
theorem w13_counterexample : ∃ μ : Fin 1 ≃. Fin 1,
    (∀ m w, μ m = some w → Acceptable (oneSeatA m) w) ∧ ¬ IsIR oneSeatA oneSeatX μ :=
  ⟨oneSeatMatched, by unfold Acceptable; decide, oneSeat_values.1⟩

/-! ## Week 2 worked example: maximum size is not stability -/

/-- Applicants `A = 0`, `B = 1`: `A : x ≻ y ≻ ∅`, `B : x ≻ ∅ ≻ y`. Programs `x = 0`, `y = 1`:
`x : A ≻ B ≻ ∅`, `y : A ≻ ∅ ≻ B`. The same ranks serve both sides. -/
abbrev w2 : MPrefsSingle (Fin 2) (Fin 2) := fun i =>
  rankOrder (fun p => if i = 0 then p.elim 2 ![0, 1] else p.elim 1 ![0, 2]) (by revert i; decide)

abbrev mk (f g : Fin 2 → Option (Fin 2)) (h : ∀ a b, a ∈ g b ↔ b ∈ f a) : Fin 2 ≃. Fin 2 :=
  ⟨f, g, h⟩

abbrev aEmpty := mk ![none, none] ![none, none] (by decide)
abbrev aBx := mk ![none, some 0] ![some 1, none] (by decide)
abbrev aAy := mk ![some 1, none] ![none, some 0] (by decide)
abbrev aAyBx := mk ![some 1, some 0] ![some 1, some 0] (by decide)
abbrev aAx := mk ![some 0, none] ![some 0, none] (by decide)
abbrev aBy := mk ![none, some 1] ![none, some 1] (by decide)
abbrev aAxBy := mk ![some 0, some 1] ![some 0, some 1] (by decide)

/-- All seven assignments (as counted by `natCard_pequiv_fin_two`), each exactly once. -/
theorem w2_cases (μ : Fin 2 ≃. Fin 2) :
    μ = aEmpty ∨ μ = aBx ∨ μ = aAy ∨ μ = aAyBx ∨ μ = aAx ∨ μ = aBy ∨ μ = aAxBy := by
  have two : ∀ p : Fin 2, p = 0 ∨ p = 1 := by decide
  have ext : ∀ ν : Fin 2 ≃. Fin 2, μ 0 = ν 0 → μ 1 = ν 1 → μ = ν := fun ν h0 h1 =>
    PEquiv.ext fun i => by rcases two i with rfl | rfl <;> assumption
  rcases h0 : μ 0 with _ | p <;> rcases h1 : μ 1 with _ | q
  · exact Or.inl (ext _ h0 h1)
  · rcases two q with rfl | rfl
    · exact Or.inr (Or.inl (ext _ h0 h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext _ h0 h1))))))
  · rcases two p with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext _ h0 h1)))))
    · exact Or.inr (Or.inr (Or.inl (ext _ h0 h1)))
  · rcases two p with rfl | rfl <;> rcases two q with rfl | rfl
    · exact absurd (μ.inj h0 h1) (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext _ h0 h1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ext _ h0 h1))))
    · exact absurd (μ.inj h0 h1) (by decide)

/-- The five assignments over mutually acceptable edges are exactly the IR ones; the two that use
`By` fail IR. -/
theorem w2_isIR_iff (μ : Fin 2 ≃. Fin 2) :
    IsIR w2 w2 μ ↔ μ = aEmpty ∨ μ = aBx ∨ μ = aAy ∨ μ = aAyBx ∨ μ = aAx := by
  have hBy : ¬ IsIR w2 w2 aBy := by unfold IsIR; decide
  have hAxBy : ¬ IsIR w2 w2 aAxBy := by unfold IsIR; decide
  have hir : IsIR w2 w2 aEmpty ∧ IsIR w2 w2 aBx ∧ IsIR w2 w2 aAy ∧ IsIR w2 w2 aAyBx ∧
      IsIR w2 w2 aAx := by unfold IsIR; decide
  constructor
  · intro h
    rcases w2_cases μ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp_all

/-- Nobody matched: blocked by `(A,x)`, `(A,y)`, `(B,x)`, all vacancies. -/
theorem w2_blocks_empty : (∀ m w, Blocks w2 w2 aEmpty m w ↔ (m, w) ∈ [(0, 0), (0, 1), (1, 0)]) ∧
    aEmpty.symm 0 = none ∧ aEmpty.symm 1 = none := by
  unfold Blocks; decide

/-- `{Bx}`: blocked by `(A,x)`, replacing B, and `(A,y)`, a vacancy. -/
theorem w2_blocks_Bx : (∀ m w, Blocks w2 w2 aBx m w ↔ (m, w) ∈ [(0, 0), (0, 1)]) ∧
    aBx.symm 0 = some 1 ∧ aBx.symm 1 = none := by
  unfold Blocks; decide

/-- `{Ay}`: blocked by `(A,x)` and `(B,x)`, both vacancies at x. -/
theorem w2_blocks_Ay : (∀ m w, Blocks w2 w2 aAy m w ↔ (m, w) ∈ [(0, 0), (1, 0)]) ∧
    aAy.symm 0 = none := by
  unfold Blocks; decide

/-- `{Ay, Bx}`, the maximum matching: blocked by `(A,x)` alone, replacing B. -/
theorem w2_blocks_AyBx : (∀ m w, Blocks w2 w2 aAyBx m w ↔ (m, w) ∈ [(0, 0)]) ∧
    aAyBx.symm 0 = some 1 := by
  unfold Blocks; decide

/-- `{Ax}`: no blocking pair. -/
theorem w2_blocks_Ax : ∀ m w, ¬ Blocks w2 w2 aAx m w := by
  unfold Blocks; decide

/-- The unique stable assignment is `{Ax}`, of size 1, while `{Ay, Bx}` has size 2. -/
theorem w2_isStable_iff (μ : Fin 2 ≃. Fin 2) : IsStableSingle w2 w2 μ ↔ μ = aAx := by
  rw [isStableSingle_iff, w2_isIR_iff]
  constructor
  · rintro ⟨h | h | h | h | h, hb⟩ <;> subst h
    · exact absurd ((w2_blocks_empty.1 0 0).2 (by decide)) (hb 0 0)
    · exact absurd ((w2_blocks_Bx.1 0 0).2 (by decide)) (hb 0 0)
    · exact absurd ((w2_blocks_Ay.1 0 0).2 (by decide)) (hb 0 0)
    · exact absurd ((w2_blocks_AyBx.1 0 0).2 (by decide)) (hb 0 0)
    · rfl
  · rintro rfl
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), w2_blocks_Ax⟩

theorem w2_sizes : (univ.filter fun i => (aAx i).isSome).card = 1 ∧
    (univ.filter fun i => (aAyBx i).isSome).card = 2 := by
  decide

/-! ## Exercise 2.1: the table entries for `{Bx}`, side by side -/

/-- `(A,x)`: `x ≻_A ∅ = μ(A)` and `A ≻_x B = μ(x)`, a replacement block. -/
theorem w21_Ax : aBx 0 = none ∧ (w2 0).lt (some 0) none ∧ aBx.symm 0 = some 1 ∧
    (w2 0).lt (some 0) (some 1) := by
  decide

/-- `(A,y)`: `y ≻_A ∅ = μ(A)` and `A ≻_y ∅ = μ(y)`, a vacancy block. -/
theorem w21_Ay : aBx 0 = none ∧ (w2 0).lt (some 1) none ∧ aBx.symm 1 = none ∧
    (w2 1).lt (some 0) none := by
  decide

/-- `(B,x)` is matched, so it does not block; `(B,y)` is not a mutually acceptable edge (neither
side accepts the other). -/
theorem w21_B : aBx 1 = some 0 ∧ ¬ Blocks w2 w2 aBx 1 0 ∧ ¬ Acceptable (w2 1) 1 ∧
    ¬ Acceptable (w2 1) 1 ∧ ¬ Blocks w2 w2 aBx 1 1 := by
  unfold Blocks Acceptable; decide

/-! ## Exercise 2.2: B is unmatched in every stable assignment -/

/-- **Exercise 2.2**, by the hand argument: if B were matched, it would be to x (y is
unacceptable to B); then A is not at x, so `x ≻_A μ(A)`, and `A ≻_x B`: `(A,x)` blocks. -/
theorem w22 {μ : Fin 2 ≃. Fin 2} (h : IsStableSingle w2 w2 μ) : μ 1 = none := by
  cases hb : μ 1 with
  | none => rfl
  | some p =>
    exfalso
    have hp : p = 0 := by
      by_contra hp
      have hp1 : p = 1 := by omega
      subst hp1
      exact h.1 1 (by rw [hb]; decide)
    subst hp
    have hA : μ 0 ≠ some 0 := fun hA => absurd (μ.inj hA hb) (by decide)
    have h1 : (w2 0).lt (some 0) (μ 0) := by
      cases ha : μ 0 with
      | none => decide
      | some q =>
        rw [ha] at hA
        have hq : q = 1 := by
          have : q ≠ 0 := fun e => hA (by rw [e])
          omega
        subst hq
        decide
    have h2 : (w2 0).lt (some 0) (μ.symm 0) := by rw [μ.eq_some_iff.2 hb]; decide
    exact h.2.2 0 0 ⟨h1, h2⟩

/-! ## An embedding with different applicant and program labels -/

/-- The sole matched applicant `0` maps to program `1`. -/
private def zeroToOne : ({0} : Finset (Fin 2)) ↪ Fin 2 where
  toFun _ := 1
  inj' := fun a b _ => Subtype.ext ((Finset.mem_singleton.mp a.property).trans
    (Finset.mem_singleton.mp b.property).symm)

example :
    let s : Finset (Fin 2) := {0}
    let μ := ofEmbedding s zeroToOne
    μ 0 = some 1 ∧ μ 1 = none ∧ dom μ = s ∧
      toEmbedding ⟨μ, dom_ofEmbedding s zeroToOne⟩ = zeroToOne ∧
      (fiberEquiv (β := Fin 2) s).symm zeroToOne = ⟨μ, dom_ofEmbedding s zeroToOne⟩ := by
  dsimp only
  refine ⟨?_, ?_, dom_ofEmbedding _ _, (fiberEquiv _).apply_symm_apply zeroToOne, rfl⟩
  · simp [ofEmbedding, zeroToOne]
    rfl
  · simp [ofEmbedding]

end MatchingMarketsWeeksOneTwo
