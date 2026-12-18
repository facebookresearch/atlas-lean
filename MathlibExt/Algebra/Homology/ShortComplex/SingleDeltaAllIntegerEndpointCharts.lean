/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaBoundaryKernelQuotient

/-!
# All-integer boundaries in actual original endpoint charts

For genuine short exact S and actual b₁:S₁≅K,b₃:S₃≅Q, the all-integer
native boundary is transported to Hom(P,Q[n])→Hom(P,K[m]) by those charts.
Only the original source class and target coordinates change. Zero-boundary
lifting and boundary-image exactness retain the original middle object S₂.
The charts are actual isomorphisms, not an expected homology decomposition.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {S : ShortComplex C} (hS : S.ShortExact)
  {K Q : C} (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q)
  (P : DerivedCategory C) (n m : ℤ) (hnm : n + 1 = m)

/-- **Actual endpoint coordinates give the original all-integer charted boundary.**
For x:P→single(Q)[n], precompose its endpoint by shifted single(b₃⁻¹),
apply the native boundary of S, then postcompose by single(b₁)[m]. This
is an original class map Hom(P,Q[n])→Hom(P,K[m]), with n+1=m.

Source: derived here.
-/
def singleDeltaBoundaryInCharts
    (x : P ⟶ ((singleFunctor C 0).obj Q)⟦n⟧) :
    P ⟶ ((singleFunctor C 0).obj K)⟦m⟧ :=
  singleDeltaBoundary hS P n m hnm
    (x ≫ ((singleFunctor C 0).map b₃.inv)⟦n⟧') ≫
      ((singleFunctor C 0).map b₁.hom)⟦m⟧'

/-- **Removing actual endpoint coordinates recovers the native original boundary.**
For x:P→single(S₃)[n], first map x to the original chart Q and apply
singleDeltaBoundaryInCharts. Postcompose with single(b₁⁻¹)[m] to recover
the native boundaryS(x). Both endpoint inverse identities are actual native maps.

Source: derived here.
-/
theorem singleDeltaBoundaryInCharts_recover
    (x : P ⟶ ((singleFunctor C 0).obj S.X₃)⟦n⟧) :
    singleDeltaBoundaryInCharts hS b₁ b₃ P n m hnm
        (x ≫ ((singleFunctor C 0).map b₃.hom)⟦n⟧') ≫
      ((singleFunctor C 0).map b₁.inv)⟦m⟧' =
        singleDeltaBoundary hS P n m hnm x := by
  simp [singleDeltaBoundaryInCharts, Category.assoc, ← Functor.map_comp]

/-- **Actual endpoint charts detect zero boundary of the same original source class.**
For x:P→single(Q)[n], the charted boundary is zero iff the original
class x;single(b₃⁻¹)[n] has native boundary zero. The target chart b₁
is cancellable, so no expected exactness or vanishing hypothesis is introduced.

Source: derived here.
-/
theorem singleDeltaBoundaryInCharts_eq_zero_iff
    (x : P ⟶ ((singleFunctor C 0).obj Q)⟦n⟧) :
    singleDeltaBoundaryInCharts hS b₁ b₃ P n m hnm x = 0 ↔
      singleDeltaBoundary hS P n m hnm
        (x ≫ ((singleFunctor C 0).map b₃.inv)⟦n⟧') = 0 := by
  rw [singleDeltaBoundaryInCharts,
    ← cancel_mono (((singleFunctor C 0).map b₁.hom)⟦m⟧'), zero_comp]

/-- **A zero charted boundary is exactly an original middle-object lift.**
For x:P→single(Q)[n], the actual middle lift y:P→single(S₂)[n] satisfies
y;single(S.g)[n];single(b₃)[n]=x. This is native exactness after actual
source chart cancellation; the same S₂ is retained without a model replacement.

Source: derived here.
-/
theorem singleDeltaBoundaryInCharts_eq_zero_iff_original_lift
    (x : P ⟶ ((singleFunctor C 0).obj Q)⟦n⟧) :
    singleDeltaBoundaryInCharts hS b₁ b₃ P n m hnm x = 0 ↔
      ∃ y : P ⟶ ((singleFunctor C 0).obj S.X₂)⟦n⟧,
        y ≫ ((singleFunctor C 0).map S.g)⟦n⟧' ≫
          ((singleFunctor C 0).map b₃.hom)⟦n⟧' = x := by
  rw [singleDeltaBoundaryInCharts_eq_zero_iff,
    singleDeltaBoundary_eq_zero_iff_lift]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have ht := congrArg (fun f => f ≫ ((singleFunctor C 0).map b₃.hom)⟦n⟧') hy
    simpa [Category.assoc, ← Functor.map_comp] using ht
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have ht := congrArg (fun f => f ≫ ((singleFunctor C 0).map b₃.inv)⟦n⟧') hy
    simpa [Category.assoc, ← Functor.map_comp] using ht

/-- **The charted boundary image is the actual original first-map kernel in K coordinates.**
For y:P→single(K)[m], the obstruction is y;single(b₁⁻¹)[m];single(S.f)[m].
It vanishes iff y is chartedBoundary(x) for an original Q-coordinate class
in degree n. Native boundary-target exactness and chart inverse identities
supply the actual witness, not an assumed decomposition of the target group.

Source: derived here.
-/
theorem singleDeltaBoundaryInCharts_image_iff
    (y : P ⟶ ((singleFunctor C 0).obj K)⟦m⟧) :
    y ≫ ((singleFunctor C 0).map b₁.inv)⟦m⟧' ≫
        ((singleFunctor C 0).map S.f)⟦m⟧' = 0 ↔
      ∃ x : P ⟶ ((singleFunctor C 0).obj Q)⟦n⟧,
        singleDeltaBoundaryInCharts hS b₁ b₃ P n m hnm x = y := by
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (singleDeltaBoundary_image_iff hS P n m hnm
      (y ≫ ((singleFunctor C 0).map b₁.inv)⟦m⟧')).mp hy
    refine ⟨x ≫ ((singleFunctor C 0).map b₃.hom)⟦n⟧', ?_⟩
    have ht := congrArg (fun f => f ≫ ((singleFunctor C 0).map b₁.hom)⟦m⟧') hx
    simpa [singleDeltaBoundaryInCharts, Category.assoc, ← Functor.map_comp] using ht
  · rintro ⟨x, rfl⟩
    have hz := singleDeltaBoundary_comp_first hS P n m hnm
      (x ≫ ((singleFunctor C 0).map b₃.inv)⟦n⟧')
    simpa [singleDeltaBoundaryInCharts, Category.assoc, ← Functor.map_comp] using hz

end CategoryTheory.ShortComplex
