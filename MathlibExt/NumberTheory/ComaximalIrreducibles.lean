/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.LinearCombination

/-!
# The Euclidean criterion for pairwise comaximal irreducibles

A nonzero nonunit seed keeps each Euclidean construction away from zero, including the
first step. Taking an irreducible divisor preserves the comaximality already established.

## References

* P. L. Clark, *The Euclidean Criterion for Irreducibles*, Theorem 2.3(b), p. 3,
  <https://web.archive.org/web/20210228210855id_/http://alpha.math.uga.edu/~pete/Euclidean_Criterion_homepage.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **Clark's Euclidean criterion for irreducibles.**
In a nonfield domain, assume that each nonzero $x$ admits $y$ with $1+yx$ a nonunit and
that every nonzero nonunit has an irreducible divisor. There is an infinite sequence of
pairwise comaximal, pairwise nonassociate irreducibles.

Source: P. L. Clark, *The Euclidean Criterion for Irreducibles*, Theorem 2.3(b), p. 3,
<https://web.archive.org/web/20210228210855id_/http://alpha.math.uga.edu/~pete/Euclidean_Criterion_homepage.pdf>. -/
public theorem clark_pairwise_comaximal_irreducibles {R : Type*} [CommRing R] [IsDomain R]
    (hn : ¬IsField R) (hE : ∀ x : R, x ≠ 0 → ∃ y : R, ¬IsUnit (y*x+1))
    (hF : ∀ x : R, x ≠ 0 → ¬IsUnit x → ∃ z : R, Irreducible z ∧ z ∣ x) :
    ∃ f : ℕ → R, (∀ n, Irreducible (f n)) ∧ Pairwise (fun i j ↦ IsCoprime (f i) (f j)) ∧
      Pairwise (fun i j ↦ ¬Associated (f i) (f j)) := by
  classical
  obtain ⟨a,ha,hu⟩ := Ring.exists_not_isUnit_of_not_isField hn
  have hf : ∀ s : Finset R, (∀ z ∈ s, Irreducible z) →
      ∃ z : R, Irreducible z ∧ ∀ x ∈ s, IsCoprime x z := by
    intro s hs
    let t := ∏ x ∈ s, x
    have ht₀ : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hs i hi).ne_zero
    obtain ⟨y,hy⟩ := hE (a*t) (mul_ne_zero ha ht₀)
    have hz : y*(a*t)+1 ≠ 0 := by
      intro he; apply hu; apply isUnit_of_dvd_one
      exact ⟨-(y*t), by linear_combination he⟩
    obtain ⟨z,hi,hd⟩ := hF _ hz hy
    refine ⟨z,hi,fun x hx ↦ ?_⟩
    have ht : x ∣ t := Finset.dvd_prod_of_mem id hx
    obtain ⟨r,hr⟩ := ht
    apply IsCoprime.of_isCoprime_of_dvd_right _ hd
    exact ⟨-(y*a*r),1,by rw [hr]; ring⟩
  obtain ⟨f,hi,hc⟩ := exists_seq_of_forall_finset_exists Irreducible IsCoprime hf
  have H : Pairwise (fun i j ↦ IsCoprime (f i) (f j)) := fun {i j} hij ↦
    (lt_or_gt_of_ne hij).elim (hc i j) (fun h ↦ (hc j i h).symm)
  exact ⟨f,hi,H,fun {i j} hij he ↦ (hi i).not_isUnit ((H hij).isUnit_of_dvd he.dvd)⟩

end MathlibExt.NumberTheory
