/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndHigherLiftFibers

/-!
# Actual source-End coefficients which make higher Ext classes lift

The canonical boundary and quotient charts are linear over the actual
opposite source-End ring. An original source coefficient annihilates the
higher quotient class exactly when it annihilates the actual native boundary,
equivalently when its source Ext image lifts through the projection. Source
endomorphism precomposition agrees with that scalar action, with full scalar
equivariance stated only for actual commuting coefficients.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (M : C) (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)

/-- **A source coefficient kills the actual higher quotient class exactly when
it kills its boundary.**
For actual `M,S,hS,n,a,α`, the scalar is in `(End M)ᵐᵒᵖ`; the earned native
quotient and boundary maps retain the original source action.

Source: actual canonical source-End linearity and the earned higher quotient zero criterion.
-/
theorem shortExactLiftQuotient_scalar_zero_iff (a : (End M)ᵐᵒᵖ) (α : object M n S.X₃) :
    a • (Submodule.Quotient.mk α : shortExactLiftQuotient M S n) = 0 ↔
      a • (shortExactBoundary M S hS n).hom α = 0 := by
  change a • ((functor M n).map S.g).hom.range.mkQ α = 0 ↔ _
  rw [← ((functor M n).map S.g).hom.range.mkQ.map_smul a α,
    shortExactLiftQuotient_zero_iff M S hS n (a • α),
    (shortExactBoundary M S hS n).hom.map_smul a α]

/-- **A source coefficient makes an actual higher class lift precisely when it kills the boundary.**
For actual `M,S,hS,n,a,α`, zero of `a • boundary(α)` gives an original degree
`n` projection lift of the actual source coefficient class `a • α`.

Source: actual source-End boundary linearity and native covariant Ext lifting.
-/
theorem shortExactCoefficient_lift_iff (a : (End M)ᵐᵒᵖ) (α : object M n S.X₃) :
    a • (shortExactBoundary M S hS n).hom α = 0 ↔
      ∃ β : Ext M S.X₂ n, β.comp (Ext.mk₀ S.g) (add_zero n) = a • α := by
  rw [← (shortExactBoundary M S hS n).hom.map_smul a α,
    shortExactBoundary_zero_iff M S hS n (a • α)]

/-- **An actual powered boundary annihilation supplies an original powered source-class lift.**
For actual `M,S,hS,n,a,k,α`, the displayed coefficient power kills the actual
native boundary and hence the original class `(a^k) • α` has a projection Ext lift.

Source: earned actual coefficient lifting criterion with the original source-End power.
-/
theorem shortExactCoefficient_power_lift
    (a : (End M)ᵐᵒᵖ) (k : ℕ) (α : object M n S.X₃)
    (ha : (a ^ k) • (shortExactBoundary M S hS n).hom α = 0) :
    ∃ β : Ext M S.X₂ n, β.comp (Ext.mk₀ S.g) (add_zero n) = (a ^ k) • α :=
  (shortExactCoefficient_lift_iff M S hS n (a ^ k) α).mp ha

/-- **Actual finite source combinations lift precisely when their native
boundary combination is zero.**
For actual `M,S,hS,n`, finite original coefficients `a_i` and classes `α_i`
retain their source-End action in the native sum and degree-raising boundary.

Source: canonical source-End boundary additivity/scalar linearity and native Ext lifting.
-/
theorem shortExactCoefficient_sum_lift_iff
    {ι : Type*} [Fintype ι] (a : ι → (End M)ᵐᵒᵖ) (α : ι → object M n S.X₃) :
    (∑ i, a i • (shortExactBoundary M S hS n).hom (α i)) = 0 ↔
      ∃ β : Ext M S.X₂ n, β.comp (Ext.mk₀ S.g) (add_zero n) = ∑ i, a i • α i := by
  rw [← shortExactBoundary_zero_iff M S hS n (∑ i, a i • α i)]
  simp only [map_sum, map_smul]

/-- **The actual source-coefficient quotient map of an endomorphism is its
canonical scalar action.**
For actual `M,S,n,a,q`, the additive quotient map induced by `a.unop.asHom`
is the original scalar action of `a∈(End M)ᵐᵒᵖ` on the higher lift quotient.

Source: native source precomposition and the canonical SourceEnd quotient module action.
-/
theorem shortExactLiftSourceMap_eq_smul
    (a : (End M)ᵐᵒᵖ) (q : shortExactLiftQuotient M S n) :
    shortExactLiftSourceMap M S n a.unop.asHom q = a • q := by
  refine Quotient.inductionOn' q ?_
  intro α
  rfl

/-- **Actual commuting source coefficients give scalar-equivariant source quotient transport.**
For actual `M,S,n,a,b,q`, the explicit `Commute a b` relation identifies the
two original scalar product orders; no equivariance for arbitrary noncommuting Ends is assumed.

Source: earned source-map/scalar identification and the original source-End commuting relation.
-/
theorem shortExactLiftSourceMap_smul_of_commute
    (a b : (End M)ᵐᵒᵖ) (hab : Commute a b) (q : shortExactLiftQuotient M S n) :
    shortExactLiftSourceMap M S n b.unop.asHom (a • q) =
      a • shortExactLiftSourceMap M S n b.unop.asHom q := by
  rw [shortExactLiftSourceMap_eq_smul, shortExactLiftSourceMap_eq_smul,
    smul_smul, smul_smul, hab.eq]

end CategoryTheory.Abelian.Ext.SourceEnd
