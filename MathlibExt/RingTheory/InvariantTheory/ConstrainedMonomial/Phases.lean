/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Tactic

/-!
# Diagonal phases with a constraint on their product
-/

@[expose] public noncomputable section
open MvPolynomial
namespace ConstrainedMonomial
variable {I F : Type*} [Fintype I] [Field F] {d q k : ℕ}

/-- **Allowed phases are constrained by their product, not their determinant.**
Each nonzero entry is a $d$th root of unity and the product of the entries has $q$th power
one. These diagonal choices form a subgroup. A permutation of the coordinate axes does not
contribute its sign to this test.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.7, printed pp. 325–326, for the prime-field group.
The same subgroup definition over an arbitrary field is derived here. -/
def phases (I F : Type*) [Fintype I] [Field F] (d q : ℕ) : Subgroup (I → rootsOfUnity d F) where
  carrier := {a | (∏ i, a i) ^ q = 1}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; change (∏ i, a i * b i) ^ q = 1
                 rw [Finset.prod_mul_distrib, mul_pow, ha, hb, one_mul]
  inv_mem' := by intro a ha; change (∏ i, (a i)⁻¹) ^ q = 1; rw [Finset.prod_inv_distrib,
                    inv_pow, ha, inv_one]

def weight (m : I →₀ ℕ) : (I → rootsOfUnity d F) →* rootsOfUnity d F where
  toFun a := ∏ i, a i ^ m i
  map_one' := by simp
  map_mul' a b := by simp [mul_pow, Finset.prod_mul_distrib]

private def axis {A : Type*} [One A] [DecidableEq I] (i : I) (x : A) : I → A :=
  Pi.mulSingle (M := fun _ : I => A) i x
private lemma axisWeight [DecidableEq I] (u : rootsOfUnity d F) (i : I) (m : I →₀ ℕ) :
    weight m (axis i u) = u ^ m i := by
  change ∏ j, (axis i u j) ^ m j = _
  rw [Finset.prod_eq_single i]; · simp [axis]
  · intro j _ h; simp [axis, Pi.mulSingle_eq_of_ne h]
  · simp
private lemma axisProd [DecidableEq I] (u : rootsOfUnity d F) (i : I) :
    ∏ j, (axis i u j) = u := by
  rw [Finset.prod_eq_single i]; · simp [axis]
  · intro j _ h; simp [axis, Pi.mulSingle_eq_of_ne h]
  · simp

lemma phase_pow (a : rootsOfUnity d F) : a ^ d = 1 := Subtype.ext a.property

/-- **A constrained diagonal character is trivial exactly on common-residue exponents.**
Write $d=qk$ with $q,k>0$ and choose a primitive $d$th root. An exponent vector is trivial
on all allowed phases exactly when its entries are congruent to one another modulo $d$ and
are each divisible by $q$. Thus the surviving residues are $0,q,\ldots,(k-1)q$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.7, printed pp. 325–326, for the constrained
invariants. The character criterion is derived here. -/
theorem weight_trivial [Nonempty I] (hk : 0 < k) {u : rootsOfUnity (q * k) F}
    (hu : IsPrimitiveRoot u (q * k)) (m : I →₀ ℕ) :
    (∀ a : phases I F (q * k) q, weight m a.val = 1) ↔
      (∀ i j, m i % (q * k) = m j % (q * k)) ∧ ∀ i, q ∣ m i := by
  classical
  constructor
  · intro h; constructor
    · intro i j
      let a := axis i u / axis j u
      have ha : a ∈ phases I F (q * k) q := by
        change (∏ t, axis i u t / axis j u t) ^ q = 1
        rw [Finset.prod_div_distrib, axisProd, axisProd]; simp
      have e := h ⟨a, ha⟩; change weight m (axis i u / axis j u) = 1 at e
      rw [map_div, axisWeight, axisWeight, div_eq_one] at e
      exact (pow_eq_pow_iff_modEq.mp e : Nat.ModEq (orderOf u) (m i) (m j)) |>.of_dvd
        (by rw [← hu.eq_orderOf])
    · intro i
      have ha : axis i (u ^ k) ∈ phases I F (q * k) q := by
        change (∏ t, axis i (u ^ k) t) ^ q = 1
        rw [axisProd, ← pow_mul, Nat.mul_comm k q, hu.pow_eq_one]
      have e := h ⟨_, ha⟩; rw [axisWeight, ← pow_mul] at e
      have dv := hu.dvd_of_pow_eq_one _ e
      rw [Nat.mul_comm q k] at dv
      exact (Nat.dvd_of_mul_dvd_mul_left hk dv)
  · rintro ⟨hr, hm⟩ a
    let j : I := Classical.choice inferInstance
    have dvd : q ∣ m j % (q * k) := Nat.dvd_mod_iff (Nat.dvd_mul_right q k) |>.mpr (hm j)
    obtain ⟨v, hv⟩ := dvd
    change ∏ i, a.val i ^ m i = 1
    have e (i : I) : a.val i ^ m i = a.val i ^ (m j % (q * k)) := by
      rw [← hr i j]; exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _).symm (phase_pow _)
    simp_rw [e]; rw [Finset.prod_pow, hv, pow_mul, a.property, one_pow]

end ConstrainedMonomial
