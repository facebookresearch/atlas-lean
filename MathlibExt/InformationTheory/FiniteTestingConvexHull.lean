/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Card

namespace InformationTheory

open Set Finset

/-- **Randomized versus deterministic binary tests.** Let $P$ and $Q$ be probability laws on a
finite alphabet $A$. As the acceptance function $t : A \to [0,1]$ varies, the pairs
$(\mathbb E_P[t],\mathbb E_Q[t])$ form the convex hull of the event points
$(P(S),Q(S))$ for $S \subseteq A$. This hull is closed and has at most $2^{|A|}$ extreme points.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.1, Theorem 14.3 and (14.4), pp. 279–280, finite-alphabet case.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finite_testing_region_convexHull {A : Type*} [Fintype A] (p q : PMF A) :
    let R := (fun t : A → ℝ => (∑ a, (p a).toReal * t a, ∑ a, (q a).toReal * t a)) '' Set.Icc 0 1
    let E := Set.range fun s : Finset A => (∑ a ∈ s, (p a).toReal, ∑ a ∈ s, (q a).toReal)
    R = convexHull ℝ E ∧ R = closure (convexHull ℝ E) ∧
      (R.extremePoints ℝ).ncard ≤ 2 ^ Fintype.card A := by
  classical
  let L : (A → ℝ) →ₗ[ℝ] ℝ × ℝ := {
    toFun := fun t => (∑ x, (p x).toReal * t x, ∑ x, (q x).toReal * t x)
    map_add' := by intro f g; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by intro a f; ext <;> simp [Finset.mul_sum, mul_left_comm] }
  let V := Set.univ.pi fun _ : A => ({0,1} : Set ℝ)
  have hcube : convexHull ℝ V = Set.Icc 0 1 := by
    rw [convexHull_pi]; simp [convexHull_pair, Set.pi_univ_Icc]; rfl
  let pts := fun s : Finset A => (∑ a ∈ s, (p a).toReal, ∑ a ∈ s, (q a).toReal)
  have hE : L '' V = Set.range pts := by
    ext v; constructor
    · rintro ⟨t,ht,rfl⟩
      let s := Finset.univ.filter fun a => t a = 1
      refine ⟨s, ?_⟩
      have h (r : PMF A) : ∑ a ∈ s, (r a).toReal = ∑ a, (r a).toReal * t a := by
        rw [sum_filter]; apply sum_congr rfl; intro a _
        have h01 := ht a (Set.mem_univ a)
        rcases h01 with h0 | h1 <;> simp_all
      exact Prod.ext (h p) (h q)
    · rintro ⟨s,rfl⟩
      refine ⟨fun a => if a ∈ s then 1 else 0, fun a _ => by by_cases h : a ∈ s <;> simp [h], ?_⟩
      dsimp [L,pts]; simp [mul_ite]
  have hR : L '' Set.Icc 0 1 = convexHull ℝ (Set.range pts) := by
    rw [← hcube, LinearMap.image_convexHull, hE]
  change L '' Set.Icc 0 1 = _ ∧ _
  refine ⟨hR, hR.trans ((Set.finite_range pts).isClosed_convexHull ℝ).closure_eq.symm, ?_⟩
  change ((L '' Set.Icc 0 1).extremePoints ℝ).ncard ≤ _
  rw [hR]
  refine (Set.ncard_le_ncard extremePoints_convexHull_subset (Set.finite_range pts)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (s := (Set.univ : Set (Finset A)))).trans_eq (by simp)

end InformationTheory
