/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Sketching.MinHash
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Locality-sensitive hash families

A probability mass function on hashes into a finite type is locality-sensitive when its
collision probabilities have a lower bound on all pairs at distance at most `d₁` and an
upper bound on all pairs at distance at least `d₂`, with `d₁ < d₂`. Both thresholds are
inclusive; the definition imposes no bound between them. The input type need not be finite,
and the distance is a supplied real-valued function, without metric axioms.

On the nonempty subsets of a finite linearly ordered universe, the hash obtained from a
uniform permutation is sensitive for Jaccard distance with bounds `1 - d₁` and `1 - d₂`
when `0 ≤ d₁ < d₂ ≤ 1`. This follows from the existing MinHash collision law.

## References

* Jure Leskovec, Anand Rajaraman and Jeffrey D. Ullman, *Mining of Massive Datasets*,
  2nd ed., Cambridge University Press, 2014, §§3.6.1–3.6.2 (pp. 112–113).
* Piotr Indyk and Rajeev Motwani, *Approximate Nearest Neighbors: Towards Removing the Curse of
  Dimensionality*, Proceedings of the 30th Annual ACM Symposium on Theory of Computing, 1998,
  604–613, §4.2, Definition 7, an original source for locality-sensitive hashing.
* The MinHash example uses `Cslib.Bioinformatics.Sketching.MinHash.uniformOn_minHash_collision`.
-/

public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open Finset MeasureTheory ProbabilityTheory
open Cslib.Bioinformatics.Sketching.MinHash (minHash uniformOn_minHash_collision)

variable {X Y : Type*}

/-- **Locality-sensitive hash family.** For a real-valued distance function `d` on `X` and a
probability mass function `H` on hashes `X → Y` into a finite type `Y`, sensitivity requires
`d₁ < d₂`. For every pair `x, y`, if `d x y ≤ d₁` the mass of the collision event
`{h | h x = h y}` is at least `p₁`, and if `d₂ ≤ d x y` it is at most `p₂`. The event mass
is read as a real number. No bound is required in the open gap, and no metric axioms or
additional restrictions on the parameters are imposed. If `X` is empty only `d₁ < d₂` remains.
This is the hash-collision case of Leskovec, Rajaraman and Ullman, §3.6.1 (p. 112). -/
def IsLocalitySensitive [Finite Y]
    (d : X → X → ℝ) (H : PMF (X → Y)) (d₁ d₂ p₁ p₂ : ℝ) : Prop :=
  d₁ < d₂ ∧ ∀ x y,
    let p := (H.toOuterMeasure {h | h x = h y}).toReal
    (d x y ≤ d₁ → p₁ ≤ p) ∧ (d₂ ≤ d x y → p ≤ p₂)

private theorem collision_mass_eq_map_apply [DecidableEq Y] (H : PMF (X → Y)) (x y : X) :
    H.toOuterMeasure {h | h x = h y} = (H.map fun h => decide (h x = h y)) true := by
  rw [← (H.map fun h => decide (h x = h y)).toOuterMeasure_apply_singleton true,
    PMF.toOuterMeasure_map_apply]
  have he : (fun h : X → Y => decide (h x = h y)) ⁻¹' ({true} : Set Bool) =
      {h | h x = h y} := by ext h; simp
  rw [he]

/-- **Sensitivity via the Boolean collision law.** For hashes into a finite type with
decidable equality, the near and far bounds can be tested separately on the mass at `true`
in the pushforward of `H` by the collision indicator, together with `d₁ < d₂`. -/
theorem isLocalitySensitive_iff [Finite Y] [DecidableEq Y]
    (d : X → X → ℝ) (H : PMF (X → Y)) (d₁ d₂ p₁ p₂ : ℝ) :
    IsLocalitySensitive d H d₁ d₂ p₁ p₂ ↔ d₁ < d₂ ∧
      (∀ x y, d x y ≤ d₁ → p₁ ≤ ((H.map fun h => decide (h x = h y)) true).toReal) ∧
      (∀ x y, d₂ ≤ d x y → ((H.map fun h => decide (h x = h y)) true).toReal ≤ p₂) := by
  simp only [IsLocalitySensitive, collision_mass_eq_map_apply, forall_and]

/-- **MinHash is locality-sensitive for Jaccard distance.** On the nonempty subsets of a
finite linearly ordered universe `U`, draw a permutation uniformly and hash each subset
by the minimum of its permuted image, represented in `WithTop U`. For Jaccard distance
`1 - |A ∩ B| / |A ∪ B|` and `0 ≤ d₁ < d₂ ≤ 1`, this law is
`(d₁, d₂, 1 - d₁, 1 - d₂)`-sensitive. The union is nonempty, so the denominator is never
zero. The PMF is the pushforward of the uniform law on the permutations with the discrete
measurable structure; no probability assumption on the input subsets is needed.
This is the example in Leskovec, Rajaraman and Ullman, §3.6.2 (pp. 112–113). -/
theorem isLocalitySensitive_minHash {U : Type*} [Finite U] [LinearOrder U] {d₁ d₂ : ℝ}
    (_h₁ : 0 ≤ d₁) (h₁₂ : d₁ < d₂) (_h₂ : d₂ ≤ 1) :
    letI : MeasurableSpace (Equiv.Perm U) := ⊤
    letI : MeasurableSingletonClass (Equiv.Perm U) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    IsLocalitySensitive (X := {A : Finset U // A.Nonempty})
      (fun A B => 1 - ((A.val ∩ B.val).card : ℝ) / (A.val ∪ B.val).card)
      ((uniformOn (Set.univ : Set (Equiv.Perm U))).toPMF.map fun π A => minHash π A.val)
      d₁ d₂ (1 - d₁) (1 - d₂) := by
  let _ : MeasurableSpace (Equiv.Perm U) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm U) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let μ := uniformOn (Set.univ : Set (Equiv.Perm U))
  have hcoll (A B : {A : Finset U // A.Nonempty}) :
      ((μ.toPMF.map fun π (C : {C : Finset U // C.Nonempty}) => minHash π C.val).toOuterMeasure
        {h | h A = h B}).toReal = ((A.val ∩ B.val).card : ℝ) / (A.val ∪ B.val).card := by
    rw [PMF.toOuterMeasure_map_apply, ← PMF.toMeasure_apply_eq_toOuterMeasure,
      Measure.toPMF_toMeasure]
    change (uniformOn Set.univ {π : Equiv.Perm U | minHash π A.val = minHash π B.val}).toReal = _
    rw [uniformOn_minHash_collision A.val B.val (A.property.mono subset_union_left)]
    simp
  refine ⟨h₁₂, fun A B => ?_⟩
  dsimp only
  rw [hcoll]
  exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩

end Cslib.Algorithms.Lean.LocalitySensitiveHashing
