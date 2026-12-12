/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.Data.Matrix.Mul
public import MathlibExt.Dynamics.FiniteTransformationPowers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Boolean matrix powers and conjunctive updates

Represent a state by the set of its active vertices. Row `i` lists the inputs of vertex `i`,
so a positive entry in column `j` denotes the arc `j → i`. Mathlib's `SetRel.core` selects
rows whose **every** input is active; `SetRel.preimage` selects rows with **some** active input.
The latter is the ordinary OR–AND matrix action. For the conjunctive update, it is the
*inactive* vertices that propagate by that action.

Natural-number matrices keep walk multiplicities. Their positive supports forget multiplicity
and hence compute Boolean products without introducing a second matrix multiplication.

Reference: A. S. Jarrah, R. Laubenbacher and A. Veliz-Cuba, *The Dynamics of Conjunctive and
Disjunctive Boolean Network Models*, <https://doi.org/10.1007/s11538-010-9501-z>.
Numbering below is from <https://arxiv.org/abs/0805.0275v1>.
-/

@[expose] public section

namespace ConjunctiveBooleanNetwork

open Function Set
open scoped Matrix SetRel

/-- The input relation of a matrix of natural numbers: row `i` uses coordinate `j` exactly
when its entry in column `j` is positive. The magnitude of a positive entry is irrelevant.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, §2.2, Proposition 2.2 (positive-support
interpretation of the Boolean product), <https://arxiv.org/abs/0805.0275v1>. -/
def rowInputs {ι κ : Type*} (A : Matrix ι κ ℕ) : SetRel ι κ := {p | 0 < A p.1 p.2}

private theorem core_eq_compl_preimage {ι κ : Type*} (R : SetRel ι κ) (X : Set κ) :
    R.core X = (R.preimage Xᶜ)ᶜ := by
  classical
  ext i
  simp only [SetRel.mem_core, SetRel.mem_preimage, Set.mem_compl_iff]
  grind

/-- Complementing every bit is an isomorphism from the disjunctive phase graph to the
conjunctive phase graph on the same rows, including rows with no inputs.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, Theorem 1.3,
<https://arxiv.org/abs/0805.0275v1>; the empty-row convention uses empty OR and empty AND. -/
def phaseSpaceDuality {ι : Type*} (R : SetRel ι ι) :
    (fun X Y => R.preimage X = Y) ≃r (fun X Y => R.core X = Y) where
  toFun X := Xᶜ
  invFun X := Xᶜ
  left_inv := compl_compl
  right_inv := compl_compl
  map_rel_iff' := by
    intro X Y
    change R.core Xᶜ = Yᶜ ↔ R.preimage X = Y
    rw [core_eq_compl_preimage, compl_compl, compl_inj_iff]

private theorem rowInputs_mul {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ ℕ)
    (B : Matrix κ μ ℕ) :
    rowInputs (A * B) = (rowInputs A).comp (rowInputs B) := by
  ext ⟨i, j⟩
  have pos (a b : ℕ) : 0 < a * b ↔ 0 < a ∧ 0 < b := by
    simp [Nat.pos_iff_ne_zero]
  simp [rowInputs, Matrix.mul_apply, SetRel.mem_comp, Finset.sum_pos_iff, pos]

/-- After `s` conjunctive updates, node `i` is active iff all inputs in row `i` of the
positive support of `A ^ s` were active initially. This includes `s = 0`, with identity rows.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, Proposition 2.2 and Corollary 2.3,
<https://arxiv.org/abs/0805.0275v1>. -/
theorem iterate_core_eq_pow_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) (s : ℕ) :
    (rowInputs A).core^[s] = (rowInputs (A ^ s)).core := by
  induction s with
  | zero =>
    have h : rowInputs (1 : Matrix ι ι ℕ) = SetRel.id := by
      ext ⟨i, j⟩
      by_cases hij : i = j <;> simp [rowInputs, Matrix.one_apply, SetRel.id, hij]
    funext X
    simp [h]
  | succ s ih =>
    funext X
    rw [iterate_succ_apply, ih, pow_succ, rowInputs_mul, SetRel.core_comp]

/-- **Propagation of inactive coordinates.** Encode the initial active vertices by the zero
coordinates of a nonnegative integer vector `v` (for bits, put one on each inactive vertex).
After `s` conjunctive updates the active vertices are exactly the zeros of `A ^ s *ᵥ v`.
Thus the support of the matrix product tracks zeros of the Boolean state, not its ones.

Sources: derived here from Jarrah, Laubenbacher and Veliz-Cuba, Theorem 1.3 and Corollary 2.3,
<https://arxiv.org/abs/0805.0275v1>. -/
theorem iterate_eq_zero_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) (s : ℕ)
    (v : ι → ℕ) :
    (rowInputs A).core^[s] {j | v j = 0} = {i | ((A ^ s) *ᵥ v) i = 0} := by
  rw [iterate_core_eq_pow_core]
  ext i
  simp only [SetRel.mem_core, rowInputs, Set.mem_ofPred_eq, Matrix.mulVec, dotProduct,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, Nat.mul_eq_zero]
  constructor
  · intro h j
    by_cases hz : (A ^ s) i j = 0
    · exact Or.inl hz
    · exact Or.inr (h (Nat.pos_of_ne_zero hz))
  · intro h j hj
    exact (h j).resolve_left (Nat.ne_of_gt hj)

/-- With both bits feeding both outputs, the mixed state with only `true` active maps to no
active vertices under AND and to both vertices under the ordinary Boolean matrix action.

Sources: the two-node counterexample is derived here from the operations in Jarrah,
Laubenbacher and Veliz-Cuba, Theorem 1.3 and §2.2, <https://arxiv.org/abs/0805.0275v1>. -/
theorem full_two_node_mixed_state :
    let A : Matrix Bool Bool ℕ := Matrix.of fun _ _ => 1
    (rowInputs A).core {true} = ∅ ∧ (rowInputs A).preimage {true} = univ := by
  constructor <;> ext i <;> simp [rowInputs, Bool.forall_bool]

private theorem rowInputs_core_injective {ι κ : Type*} :
    Injective (SetRel.core (α := ι) (β := κ)) := by
  intro R S h
  ext ⟨i, j⟩
  have h' := congrArg (fun f : Set κ → Set ι => i ∈ f ({j}ᶜ)) h
  simpa [SetRel.mem_core] using (not_congr (Iff.of_eq h'))

/-- The Boolean power entry `(i,j)` is present exactly when deleting the single active bit
`j` from the all-ones input switches the `i`-th output of the `s`-th iterate off. Thus the
support of the matrix power is the actual dependency relation, not just an upper bound on it.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, Corollary 2.3,
<https://arxiv.org/abs/0805.0275v1>; the single-bit test is derived here. -/
theorem pow_entry_pos_iff_delete_input {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ)
    (s : ℕ) (i j : ι) : 0 < (A ^ s) i j ↔ i ∉ (rowInputs A).core^[s] ({j}ᶜ) := by
  classical
  rw [iterate_core_eq_pow_core]
  simp [rowInputs]

/-- If the positive support of `A ^ k` first repeats with a given positive offset `c` at
`k`, then `k` is the first iterate taking every state to a periodic state, and the lcm of all
least periods divides `c`. Both least indices here range over the naturals, including zero.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, Lemma 2.7, <https://arxiv.org/abs/0805.0275v1>.
The offset need only give a repetition; unlike the paper's positive indices, zero is allowed. -/
theorem height_period_of_repeat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) {k c : ℕ}
    (hc : 0 < c) (hk : IsLeast {s | rowInputs (A ^ (s + c)) = rowInputs (A ^ s)} k) :
    let f := (rowInputs A).core
    IsLeast {s | ∀ X, f^[s] X ∈ periodicPts f} k ∧ recurrentPeriod f ∣ c := by
  classical
  let f := (rowInputs A).core
  change IsLeast {s | ∀ X, f^[s] X ∈ periodicPts f} k ∧ recurrentPeriod f ∣ c
  have eqv (s : ℕ) : rowInputs (A ^ (s + c)) = rowInputs (A ^ s) ↔ f^[s] = f^[s + c] := by
    rw [show f^[s] = _ from iterate_core_eq_pow_core A s,
      show f^[s + c] = _ from iterate_core_eq_pow_core A (s + c)]
    exact eq_comm.trans rowInputs_core_injective.eq_iff.symm
  have onImage := (iterate_eq_iterate_add_iff f k c).mp ((eqv k).mp hk.1)
  have hd : recurrentPeriod f ∣ c := (recurrentPeriod_dvd_iff f).2 fun X hX => by
    obtain ⟨Y, _, hY⟩ := (bijOn_periodicPts f).surjOn.iterate k hX
    exact onImage X ⟨Y, hY⟩
  refine ⟨⟨fun X => mk_mem_periodicPts hc (onImage _ ⟨X, rfl⟩), ?_⟩, hd⟩
  intro s hs
  apply hk.2
  apply (eqv s).2
  apply (iterate_eq_iterate_add_iff f s c).2
  rintro _ ⟨X, rfl⟩
  exact (recurrentPeriod_dvd_iff f).1 hd _ (hs X)

/-- If some positive power of `A` has full support, the periodic states are precisely the
all-off and all-on states, and each is fixed. No nonconstant cycle remains.

Sources: Jarrah, Laubenbacher and Veliz-Cuba, §2.3 and Theorem 3.8 (primitive case),
<https://arxiv.org/abs/0805.0275v1>; here primitivity is witnessed by a positive matrix power. -/
theorem periodicPts_of_positive_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℕ) {k : ℕ}
    (hk : 0 < k) (hfull : ∀ i j, 0 < (A ^ k) i j) :
    let f := (rowInputs A).core
    periodicPts f = {∅, univ} ∧ IsFixedPt f ∅ ∧ IsFixedPt f univ := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let f := (rowInputs A).core
  have rows (i : ι) : ∃ j, (i, j) ∈ rowInputs A := by
    have hi : (i, i) ∈ rowInputs (A ^ (s + 1)) := hfull i i
    rw [pow_succ', rowInputs_mul] at hi
    obtain ⟨j, hij, _⟩ := hi
    exact ⟨j, hij⟩
  have off : IsFixedPt f ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨j, hij⟩ := rows i
    exact hi hij
  have onState : IsFixedPt f univ := SetRel.core_univ
  refine ⟨Set.ext fun X => ?_, off, onState⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hX
    obtain ⟨Y, _, hY⟩ := (bijOn_periodicPts f).surjOn.iterate (s + 1) hX
    change (rowInputs A).core^[s + 1] Y = X at hY
    rw [iterate_core_eq_pow_core] at hY
    rw [← hY]
    by_cases h : Y = univ
    · exact Or.inr (by rw [h, SetRel.core_univ])
    · exact Or.inl (Set.eq_empty_of_forall_notMem fun i hi =>
        h (Set.eq_univ_of_forall fun j => hi (hfull i j)))
  · rintro (rfl | rfl)
    · exact mk_mem_periodicPts Nat.one_pos (off.isPeriodicPt 1)
    · exact mk_mem_periodicPts Nat.one_pos (onState.isPeriodicPt 1)

end ConjunctiveBooleanNetwork
