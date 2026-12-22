/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.AcyclicModels.ModelBasis
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# The augmented acyclic models comparison theorem

## References

* J. F. Davis and P. Kirk,
  [*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
  §2.7.1, Theorem 2.38, p. 49.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits

namespace AlgebraicTopology.AcyclicModels

universe u v w r s
variable {A : Type u} [Category.{v} A] {R : Type r} [Ring R]

/-- **Acyclicity of an augmented complex at a model.**
At the specified model the augmentation is onto, its kernel consists of degree-one
boundaries, and every positive-dimensional cycle is a boundary. These are pointwise
conditions: the choices of primitives need not be natural in the model.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§2.7.1, Theorem 2.38, p. 49, for exact augmented complexes on the models. Here the
augmentation object may itself vary functorially. -/
structure ExactOn (Q : ChainComplex (A ⥤ ModuleCat.{w} R) ℕ) {H : A ⥤ ModuleCat.{w} R}
    (ε : Q.X 0 ⟶ H) (M : A) : Prop where
  boundary_zero : (Q.d 1 0).app M ≫ ε.app M = 0
  onto : Function.Surjective (ε.app M)
  atZero : ∀ z, ε.app M z = 0 → ∃ y, (Q.d 1 0).app M y = z
  positive : ∀ n z, (Q.d (n + 1) n).app M z = 0 → ∃ y, (Q.d (n + 2) (n + 1)).app M y = z

variable {P Q : ChainComplex (A ⥤ ModuleCat.{w} R) ℕ} {H : A ⥤ ModuleCat.{w} R}
  (b : ∀ n, ModelBasis.{u, v, w, r, s} (P.X n))
  {ε : Q.X 0 ⟶ H} (exact : ∀ n i, ExactOn Q ε ((b n).model i))

include b exact

private lemma liftZero {j : ℕ} (k : P.X j ⟶ Q.X 0) (hk : k ≫ ε = 0) :
    ∃ f : P.X j ⟶ Q.X 1, f ≫ Q.d 1 0 = k := by
  apply ((b j).exists_factor_iff _ _).mpr; intro i
  apply (exact j i).atZero
  exact congrArg (fun z : P.X j ⟶ H => z.app _ ((b j).gen i)) hk

private lemma liftPositive {j : ℕ} (n : ℕ) (k : P.X j ⟶ Q.X (n + 1))
    (hk : k ≫ Q.d (n + 1) n = 0) : ∃ f : P.X j ⟶ Q.X (n + 2), f ≫ Q.d (n + 2) (n + 1) = k := by
  apply ((b j).exists_factor_iff _ _).mpr; intro i
  apply (exact j i).positive n
  exact congrArg (fun z : P.X j ⟶ Q.X n => z.app _ ((b j).gen i)) hk

/-- **Augmentation-preserving natural chain comparisons exist by acyclic models.**
From a complex free on model generators, any compatible natural map from degree zero
to the target augmentation object extends across the augmentation to a natural chain
map. The target is required to be exact only at the models used by the source.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§2.7.1, Theorem 2.38, p. 49. The prescribed map and variable augmentation object are
the relative formulation of the augmented existence statement derived here. -/
theorem exists_comparison (a : P.X 0 ⟶ H) (ha : P.d 1 0 ≫ a = 0) :
    ∃ f : P ⟶ Q, f.f 0 ≫ ε = a := by
  obtain ⟨z, hz⟩ := ((b 0).exists_factor_iff ε a).mpr (fun i => (exact 0 i).onto _)
  obtain ⟨o, ho⟩ := liftZero b exact (P.d 1 0 ≫ z) (by rw [Category.assoc, hz, ha])
  let f := ChainComplex.mkHom P Q z o ho fun n t => by
    have h : (P.d (n + 2) (n + 1) ≫ t.2.1) ≫ Q.d (n + 1) n = 0 := by
      rw [Category.assoc, t.2.2, P.d_comp_d_assoc, zero_comp]
    have ex := liftPositive b exact n _ h
    exact ⟨ex.choose, ex.choose_spec⟩
  exact ⟨f, hz⟩

/-- **Augmentation-compatible chain comparisons are naturally chain homotopic.**
Two natural chain maps with the same composite into the augmentation object are chain
homotopic if their source is free on models and their target is exact there. The
homotopy is in the functor category, so its operators commute with every source arrow.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§2.7.1, Theorem 2.38, p. 49, uniqueness up to chain homotopy for augmented comparisons.
The version with a functorial augmentation object is derived here. -/
theorem homotopy_of_augmentation (f g : P ⟶ Q) (h : f.f 0 ≫ ε = g.f 0 ≫ ε) :
    Nonempty (Homotopy f g) := by
  let e := f - g
  have hz : e.f 0 ≫ ε = 0 := by simpa [e, sub_comp] using sub_eq_zero.mpr h
  obtain ⟨z, ez⟩ := liftZero b exact (e.f 0) hz
  have hz' : (e.f 1 - P.d 1 0 ≫ z) ≫ Q.d 1 0 = 0 := by
    rw [sub_comp, Category.assoc, ez, e.comm]; simp
  obtain ⟨o, eo⟩ := liftPositive b exact 0 _ hz'
  have one : e.f 1 = P.d 1 0 ≫ z + o ≫ Q.d 2 1 := by rw [eo]; abel
  let Ht := Homotopy.mkInductive e z ez.symm o one fun n t => by
    obtain ⟨prev, cur, rel⟩ := t
    let k := e.f (n + 2) - P.d (n + 2) (n + 1) ≫ cur
    have closed : k ≫ Q.d (n + 2) (n + 1) = 0 := by
      dsimp only [k]; rw [sub_comp, Category.assoc, e.comm, rel, comp_add]; simp
    have ex := liftPositive b exact (n + 1) k closed
    exact ⟨ex.choose, by rw [ex.choose_spec]; dsimp [k]; abel⟩
  exact ⟨(Homotopy.equivSubZero (f := f) (g := g)).symm Ht⟩

end AlgebraicTopology.AcyclicModels
