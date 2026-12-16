/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Target-set costs of random inspection orders

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling, p. 24; §2.3.3, first-witness ordering, pp. 29–30. Vadhan uses sampling and the
order of witnesses. The expected first-hit cost transform, its inversion and the four-label
ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FirstHitCostPrefixOccupations
open Finset

/-- **Mean scan length when a query marks a set of targets.** A scan of length
$n$ pays for step $k+1$ precisely when its first $k$ inspected labels all avoid the targets.
Here the query supplies the complement of the target set. The proper prefix sets are
recorded without their internal order, and an empty target costs all $n$ inspections.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling, p. 24; §2.3.3, first-witness ordering, pp. 29–30. Vadhan uses sampling and
ordered first witnesses. The target-dependent cost of the random scan is defined here. -/
noncomputable def bill {I J : Type*} [DecidableEq I] [Fintype J] (n : ℕ) (w : J → ℝ)
    (P : J → ℕ → Finset I) (S : Finset I) := ∑ j,w j*∑ k ∈ range n,if P j k⊆S then 1 else 0

private theorem prefixSum {I U : Type*} [DecidableEq I] (n : ℕ) [Fintype U]
    (v : U → ℝ) (P : U → ℕ → Finset I)
      (size : ∀ j k, k < n → (P j k).card = k) (S : Finset I) : bill n v P S=
      ∑ T ∈ S.powerset,if T.card < n then (∑ j,if P j T.card=T then v j else 0) else 0 := by
    classical
    have swapT (T : Finset I) : (if T.card < n then (∑ j,if P j T.card=T then v j else 0) else 0)=
        ∑ j,if T.card < n then (if P j T.card=T then v j else 0) else 0 := by
      by_cases lt : T.card < n <;> simp [lt]
    dsimp only [bill]; simp_rw [swapT]; rw [sum_comm]; apply sum_congr rfl; intro j _
    rw [mul_sum]; simp_rw [mul_ite,mul_one,mul_zero]
    have split k (hk : k∈range n) : (if P j k⊆S then v j else 0)=
        ∑ T ∈ S.powerset,if P j k=T then v j else 0 := by simp
    rw [sum_congr rfl split,sum_comm]; apply sum_congr rfl; intro T _
    have point k (hk : k∈range n) : (if P j k=T then v j else 0)=
        (if k=T.card then (if P j T.card=T then v j else 0) else 0) := by
      by_cases eq : P j k=T
      · have z := size j k (mem_range.mp hk); rw [eq] at z; simp [z,eq]
      · by_cases kT : k=T.card <;> simp_all
    rw [sum_congr rfl point]; simp

/-- **Mean first-hit costs on all targets identify the unordered proper prefix laws.**
On a finite alphabet assume each order inspects distinct sites, so its prefix of length $k$
has size $k$. Each expected cost is a subset sum of proper prefix-set masses, and the family
of costs determines each such mass. It need not determine correlations between the orders
within successive prefixes: two fair mixtures of orders on four labels have identical costs
but disjoint supports. Neither time histograms nor a known earlier inspection ordering are needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, sampling, p. 24; §2.3.3, first-witness ordering, pp. 29–30. Vadhan counts inputs using
their first satisfied witness. This random-order expected-cost inverse and disjoint-support
example are proved here. -/
theorem identify {I J L : Type*} [DecidableEq I] [Fintype J] [Fintype L]
    (n : ℕ) (w : J → ℝ) (v : L → ℝ) (P : J → ℕ → Finset I) (Q : L → ℕ → Finset I)
    (cp : ∀ j k, k < n → (P j k).card = k) (cq : ∀ l k, k < n → (Q l k).card = k) :
    let mass := fun (T : Finset I) ↦ ∑ j,if P j T.card=T then w j else 0
    let alt := fun (T : Finset I) ↦ ∑ l,if Q l T.card=T then v l else 0
    ((∀ S,bill n w P S=bill n v Q S) ↔ ∀ T,T.card < n → mass T=alt T) ∧
      ∃ A B : Bool → List (Fin 4),(∀ b,(A b).Perm [0,1,2,3] ∧ (B b).Perm [0,1,2,3]) ∧
        (∀ b c,A b≠B c) ∧ ∀ S : Finset (Fin 4),
          (∑ b : Bool,∑ k ∈ range 4,if ((A b).take k).toFinset⊆S then 1 else 0 : ℕ)=
          ∑ b : Bool,∑ k ∈ range 4,if ((B b).take k).toFinset⊆S then 1 else 0 := by
  classical
  intro mass alt
  have A := prefixSum n w P cp; have B := prefixSum n v Q cq
  constructor
  · constructor
    · intro h T lt; have recov k : ∀ T : Finset I,T.card=k → k < n → mass T=alt T := by
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro T size cap; have u := h T; rw [A,B] at u
          let m := fun S : Finset I ↦ if S.card < n then mass S else 0
          let a := fun S : Finset I ↦ if S.card < n then alt S else 0
          change T.powerset.sum m=T.powerset.sum a at u
          have rest : (∑ S ∈ T.powerset.erase T,m S)=∑ S ∈ T.powerset.erase T,a S := by
            apply sum_congr rfl; intro S hs; obtain ⟨ne,inc⟩ := mem_erase.mp hs
            have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp inc,ne⟩)
            dsimp [m,a]; rw [ih _ (size ▸ less) S rfl (less.trans (size ▸ cap))]
          have mem : T∈T.powerset := mem_powerset.mpr (Subset.rfl : T⊆T)
          rw [← sum_erase_add _ m mem,← sum_erase_add _ a mem,rest,add_right_inj] at u
          simpa [m,a,size,cap] using u
      exact recov _ T rfl lt
    · intro h S; rw [A,B]; apply sum_congr rfl; intro T _; by_cases lt : T.card < n
      · simpa [lt] using h T lt
      · simp [lt]
  · let A := fun b : Bool ↦ if b then ([0,1,2,3] : List (Fin 4)) else [1,0,3,2]
    let B := fun b : Bool ↦ if b then ([1,0,2,3] : List (Fin 4)) else [0,1,3,2]
    exact ⟨A,B,by decide,by decide,by decide⟩

end MathlibExt.Probability.FirstHitCostPrefixOccupations
