/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Algebra.Precomposition
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Basic

/-!
# C∞-rings of smooth functions

For a real charted space `M` with model `I`, the carrier of `smoothFunctions I M`
is the space of bundled smooth real functions. Its smooth operations are literal
pointwise composition: `Φ_f(g₀,…,gₙ₋₁)(x) = f(g₀(x),…,gₙ₋₁(x))`. In particular this
constructs `C∞(M)` for every smooth manifold. Precomposition and evaluation are
operation-preserving homomorphisms. The underlying real algebra is identified with
the pointwise algebra of smooth functions.

Only the charted-space hypotheses needed to define smooth functions are used; neither
finite dimensionality, a separation axiom, nor paracompactness is required here.

## References

* A. Kock, *Synthetic Differential Geometry*, second edition (2006), §III.5.
* I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis* (1991), §I.1.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Manifold

namespace SyntheticDifferentialGeometry.CInfinityRing

universe uE uF uG uH uH' uH'' uM uN uP

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type uH} [TopologicalSpace H]
  {H' : Type uH'} [TopologicalSpace H']
  {H'' : Type uH''} [TopologicalSpace H'']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  (K : ModelWithCorners ℝ G H'')
  (M : Type uM) [TopologicalSpace M] [ChartedSpace H M]
  (N : Type uN) [TopologicalSpace N] [ChartedSpace H' N]
  (P : Type uP) [TopologicalSpace P] [ChartedSpace H'' P]

/-- For a real charted space `M` with model `I`, the C∞-ring of smooth functions
`M → ℝ`. Its operation `eval f g` is the smooth composite `f ∘ tuple g`. -/
def smoothFunctions : CInfinityRing.{uM} where
  Carrier := C^∞⟮I, M; ℝ⟯
  eval f g := f.comp (SmoothOperation.tuple g)
  eval_proj i a := by ext x; rfl
  eval_subst f g a := by ext x; rfl

/-- Elements of the C∞-ring of smooth functions act on points by ordinary function evaluation. -/
instance smoothFunctionsFunLike : FunLike (smoothFunctions I M) M ℝ where
  coe f := (show C^∞⟮I, M; ℝ⟯ from f).val
  coe_injective _ _ hfg := ContMDiffMap.coe_injective hfg

@[ext]
private lemma smoothFunctions_ext {f g : smoothFunctions I M} (hfg : ∀ x, f x = g x) :
    f = g := DFunLike.ext f g hfg

/-- The smooth-operation structure on `C∞(M)` is pointwise smooth composition,
including when the tuple of functions has length zero. -/
@[simp]
lemma smoothFunctions_eval {n : ℕ} (f : SmoothOperation n)
    (g : Fin n → smoothFunctions I M) (x : M) :
    (smoothFunctions I M).eval f g x = f (WithLp.toLp 2 (fun i ↦ g i x)) := rfl

/-- The underlying real algebra of `smoothFunctions I M` is identified with the
pointwise real algebra of bundled smooth functions by the identity function and inverse. -/
def smoothFunctionsAlgEquiv : smoothFunctions I M ≃ₐ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
  commutes' _ := by ext x; rfl

variable {I J K M N P}

/-- Precomposition with a smooth map `f : M → N` gives the C∞-homomorphism
`C∞(N) → C∞(M)` taking `g` to `g ∘ f`. -/
def pullback (f : C^∞⟮I, M; J, N⟯) : Hom (smoothFunctions J N) (smoothFunctions I M) where
  toFun g := g.comp f
  map_eval op g := by ext x; rfl

/-- Pullback of a smooth function is its value after the given smooth map. -/
@[simp]
lemma pullback_apply (f : C^∞⟮I, M; J, N⟯) (g : smoothFunctions J N) (x : M) :
    pullback f g x = g (f x) := rfl

/-- Pullback by the identity smooth map is the identity C∞-homomorphism. -/
@[simp]
lemma pullback_id : pullback (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) =
    Hom.id (smoothFunctions I M) := by
  ext g x
  rfl

/-- Pullback reverses the order of composition of smooth maps. -/
lemma pullback_comp (f : C^∞⟮I, M; J, N⟯) (g : C^∞⟮J, N; K, P⟯) :
    pullback (g.comp f) = (pullback f).comp (pullback g) := by
  ext h x
  rfl

/-- Under the algebra comparisons, C∞-pullback agrees with precomposition
in the pointwise algebra of smooth functions. -/
lemma pullback_algebraComparison (f : C^∞⟮I, M; J, N⟯) (g : smoothFunctions J N) :
    smoothFunctionsAlgEquiv I M ((pullback f).toAlgHom g) =
      ContMDiffMap.compRightAlgHom ℝ ℝ f (smoothFunctionsAlgEquiv J N g) := by
  apply ContMDiffMap.ext
  intro x
  rfl

/-- Evaluation at a point of a real charted space is a C∞-homomorphism
`C∞(M) → ℝ`, taking each smooth function to its value at that point. -/
def evaluation (x : M) : Hom (smoothFunctions I M) real where
  toFun g := g x
  map_eval _ _ := rfl

/-- The evaluation C∞-homomorphism returns the ordinary value of the smooth function. -/
@[simp]
lemma evaluation_apply (x : M) (g : smoothFunctions I M) : evaluation x g = g x := rfl

/-- Evaluation after pullback at `x` equals evaluation at the image point `f x`. -/
lemma evaluation_pullback (f : C^∞⟮I, M; J, N⟯) (x : M) :
    (evaluation x).comp (pullback f) = evaluation (f x) := by
  ext g
  rfl

/-- Under the algebra comparisons, C∞-evaluation agrees with ordinary evaluation
of the pointwise algebra of smooth functions. -/
lemma evaluation_algebraComparison (x : M) (g : smoothFunctions I M) :
    realAlgEquiv ((evaluation x : Hom (smoothFunctions I M) real).toAlgHom g) =
      ContMDiffMap.evalRingHom x (smoothFunctionsAlgEquiv I M g) := rfl

end SyntheticDifferentialGeometry.CInfinityRing
