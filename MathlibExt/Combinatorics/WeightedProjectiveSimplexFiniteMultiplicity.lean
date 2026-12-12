/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finiteness of IDP reflexive multiplicities

For fixed, strictly increasing positive support weights, suppose some earlier weight does not
divide the largest. For any vector of positive multiplicities giving a reflexive simplex with
the integer decomposition property (IDP), the necessary remainder identities bound each
multiplicity by the largest weight. The identity modulo the largest weight bounds the earlier
multiplicities, and the identity modulo the nondivisor bounds the last.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, pp. 1–59, Theorem 3 (finiteness), Corollary 1 (the necessary identity), and the proof
  of Theorem 7 (bounding a multiplicity by its term in the remainder sum).
* Benjamin Braun, Robert Davis, and Liam Solus, *Detecting the integer decomposition property
  and Ehrhart unimodality in reflexive simplices*, Advances in Applied Mathematics 100 (2018),
  pp. 122–142, Section 3 (the original finiteness argument).
-/

namespace MetaMathlibExt

/-- **Finitely many reflexive IDP multiplicity vectors.** Let $r_1 < r_2 < \dots < r_d$ be
positive integers such that $r_j \nmid r_d$ for some $j < d$. Then there are only finitely
many vectors $x = (x_1, \dots, x_d)$ of positive integers for which the weighted projective
simplex $\Delta_{(1,q)}$ is reflexive and has the integer decomposition property, where
$q = (r_1^{x_1}, \dots, r_d^{x_d})$ consists of $x_1$ copies of $r_1$, then $x_2$ copies of
$r_2$, and so on, ending with $x_d$ copies of $r_d$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 3. -/
public theorem finite_idp_reflexive_multiplicities {d : ℕ} (r : Fin d → ℕ)
    (hrpos : ∀ i, 1 ≤ r i) (hrinc : StrictMono r)
    (hndvd : ∃ j : Fin d, ∃ h : j.val + 1 < d,
      ¬r j ∣ r ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt h) (by omega)⟩) :
    {x : Fin d → ℕ | (∀ i, 1 ≤ x i) ∧
      IsReflexive (weightedSimplexList (expandSupport r x)) ∧
      HasIDP (weightedSimplexList (expandSupport r x))}.Finite := by
  obtain ⟨j, hj, hndvd⟩ := hndvd
  let last : Fin d := ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt hj) (by omega)⟩
  have hle (i : Fin d) : i ≤ last := by
    have hi := i.isLt
    change i.val ≤ d - 1
    omega
  have hmod : 0 < r last % r j :=
    Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_iff_mod_eq_zero.mpr h))
  refine (Set.Finite.pi' (fun _ : Fin d => (Finset.Iic (r last)).finite_toSet)).subset ?_
  rintro x ⟨hxpos, href, hidp⟩
  have hvalid : ValidSupport r x :=
    ValidSupport.of_injective (Nat.zero_lt_of_lt j.isLt) hrinc.injective hrpos hxpos
  have hnec := idp_reflexive_implies_support_necessary r x hvalid href hidp
  -- A positive remainder makes its own summand at least the multiplicity.
  have bound (i k : Fin d) (hk : 0 < r i % r k) : x i ≤ r k := calc
    x i = x i * 1 := (Nat.mul_one _).symm
    _ ≤ x i * (r i % r k) := Nat.mul_le_mul_left _ hk
    _ ≤ ∑ l, x l * (r l % r k) :=
      Finset.single_le_sum_of_canonicallyOrdered (f := fun l => x l * (r l % r k))
        (Finset.mem_univ i)
    _ ≤ r k := by
      have h := hnec.sum_mod_eq k
      omega
  intro i
  apply Finset.mem_Iic.mpr
  rcases eq_or_lt_of_le (hle i) with hi | hi
  · subst i
    exact (bound last j hmod).trans (hrinc.monotone (hle j))
  · exact bound i last (by
      rw [Nat.mod_eq_of_lt (hrinc hi)]
      exact Nat.lt_of_succ_le (hrpos i))

end MetaMathlibExt
