/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.TateShafarevichAlong

/-!
# Tate-Shafarevich groups along local comparison maps

Membership in the Tate-Shafarevich group along comparison maps read at one index, the zero class,
the empty family, whose group is everything, and the case of Mathlib's Tate-Shafarevich group.
-/

open CategoryTheory

universe v w

namespace MathlibExtTest.TateShafarevichAlong

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : TopRep.{v} ℤ G} {V : Type w} {H : V → Type v} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] (φ : ∀ i, H i →ₜ* G)
  {N : ∀ i, TopRep.{v} ℤ (H i)} (loc : ∀ i, TopRep.res (φ i : H i →* G) M ⟶ N i)

example (n : ℕ) (x : continuousCohomology n M)
    (hx : x ∈ ContinuousCohomology.tateShafarevichAlong φ loc n) (i : V) :
    (ContinuousCohomology.map (φ i) (loc i) n).hom x = 0 :=
  (ContinuousCohomology.mem_tateShafarevichAlong φ loc n x).1 hx i

example (n : ℕ) :
    (0 : continuousCohomology n M) ∈ ContinuousCohomology.tateShafarevichAlong φ loc n := by
  simp

example (E : Empty → Type v) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalGroup (E i)] (ψ : ∀ i, E i →ₜ* G) {P : ∀ i, TopRep.{v} ℤ (E i)}
    (loc' : ∀ i, TopRep.res (ψ i : E i →* G) M ⟶ P i) (n : ℕ) :
    ContinuousCohomology.tateShafarevichAlong ψ loc' n = ⊤ := by
  ext x
  simp

example {K : Type v} [Field K] (f : V → Type v) [∀ i, Field (f i)] [∀ i, Algebra K (f i)]
    (A : TopRep.{v} ℤ (Field.absoluteGaloisGroup K)) (x : continuousCohomology 1 A) :
    x ∈ ContinuousCohomology.tateShafarevich f A 1 ↔ ∀ i, (ContinuousCohomology.map
      (Field.absoluteGaloisGroup.map (algebraMap K (f i))) (𝟙 _) 1).hom x = 0 := by
  rw [ContinuousCohomology.tateShafarevich_eq_tateShafarevichAlong]
  exact ContinuousCohomology.mem_tateShafarevichAlong _ _ _ _

end MathlibExtTest.TateShafarevichAlong
