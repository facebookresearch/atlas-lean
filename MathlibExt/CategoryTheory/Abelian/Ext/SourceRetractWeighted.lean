/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractCoefficient
public import MathlibExt.CategoryTheory.Preadditive.WeightedRetractEndCompression

/-!
# Integer-weighted original source operators on native Ext

For an actual retract `r : Retract X Y`, write \(p=r.i\circ r.r\).
Precomposition by \(p+m(1-p)\) is diagonal in the original native Ext chart:
it fixes the smaller component and multiplies the actual kernel component by
the integer `m`. Injectivity and surjectivity are therefore controlled precisely
by multiplication by `m` on the actual kernel, without a flatness assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open CategoryTheory.Limits.WeightedKernel

namespace CategoryTheory.Abelian.Ext

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C} (r : Retract X Y) (n : ℕ)

/-- **The weighted map is native precomposition by the original weighted projector.**
For `m : ℤ`, target `Z` and degree `n`, use \([p+m(1-p)]\smile(-)\),
where `p` is the existing native retract projector on `Y`.

Source: derived here.
-/
def sourceWeighted (Z : C) (m : ℤ) : Ext.{w} Y Z n →+ Ext.{w} Y Z n :=
  (mk₀ ((retractEndProjector r).asHom +
    m • (𝟙 Y - (retractEndProjector r).asHom))).precomp Z (zero_add n)

/-- **The original weighted source operator has its earned native class formula.**
For `α : Ext Y Z n` and `m : ℤ`,
\(W_m\alpha=E(R\alpha)+m\,K\alpha\).

Source: derived here.
-/
theorem sourceWeighted_apply (m : ℤ) (α : Ext.{w} Y Z n) :
    sourceWeighted r n Z m α =
      sourceExtension r n Z (sourceRestriction r n Z α) +
        m • (sourceKernelPart r n Z α).val := by
  let p : Y ⟶ Y := (retractEndProjector r).asHom
  have hz (f : Y ⟶ Y) : mk₀ (m • f) = m • mk₀ f :=
    map_zsmul (addEquiv₀ (X := Y) (Y := Y)).symm f m
  change (mk₀ (p + m • (𝟙 Y - p))).comp α (zero_add n) = _
  rw [mk₀_add, add_comp, hz]
  change (mk₀ p).comp α (zero_add n) +
      (α.postcomp Y (zero_add n)) (m • mk₀ (𝟙 Y - p)) = _
  rw [map_zsmul]
  have hp : (mk₀ p).comp α (zero_add n) =
      sourceExtension r n Z (sourceRestriction r n Z α) := by
    exact (sourceExtension_restriction r n α).symm
  have hsub : (mk₀ (𝟙 Y - p)).comp α (zero_add n) =
      α - sourceExtension r n Z (sourceRestriction r n Z α) := by
    have hm : mk₀ (𝟙 Y - p) = mk₀ (𝟙 Y) - mk₀ p :=
      map_sub (addEquiv₀ (X := Y) (Y := Y)).symm (𝟙 Y) p
    rw [hm]
    change (α.postcomp Y (zero_add n)) (mk₀ (𝟙 Y) - mk₀ p) = _
    rw [map_sub, mk₀_id_comp, hp]
  rw [hp, hsub, sourceKernelPart_val]

/-- **The weighted original map fixes the smaller native Ext component.**
For `α : Ext Y Z n`, \(R(W_m\alpha)=R\alpha\).

Source: derived here.
-/
@[simp]
theorem sourceRestriction_weighted (m : ℤ) (α : Ext.{w} Y Z n) :
    sourceRestriction r n Z (sourceWeighted r n Z m α) = sourceRestriction r n Z α := by
  rw [sourceWeighted_apply, map_add, sourceRestriction_extension, map_zsmul,
    (sourceKernelPart r n Z α).property, zsmul_zero, add_zero]

/-- **The weighted original map multiplies precisely the actual kernel component.**
For `α : Ext Y Z n`, \(K(W_m\alpha)=m\,K\alpha\).

Source: derived here.
-/
@[simp]
theorem sourceKernelPart_weighted (m : ℤ) (α : Ext.{w} Y Z n) :
    sourceKernelPart r n Z (sourceWeighted r n Z m α) = m • sourceKernelPart r n Z α := by
  rw [sourceWeighted_apply, map_add, sourceKernelPart_extension, map_zsmul,
    sourceKernelPart_kernel, zero_add]

/-- **The original weighted Ext map is diagonal in the actual product chart.**
For `m : ℤ` and `α : Ext Y Z n`, \(\Theta(W_m\alpha)=(R\alpha,mK\alpha)\).

Source: derived here.
-/
theorem sourceSplitEquiv_weighted (m : ℤ) (α : Ext.{w} Y Z n) :
    sourceSplitEquiv r n Z (sourceWeighted r n Z m α) =
      (sourceRestriction r n Z α, m • sourceKernelPart r n Z α) := by
  apply Prod.ext
  · exact sourceRestriction_weighted r n m α
  · exact sourceKernelPart_weighted r n m α

/-- **The weighted class vanishes exactly through the actual kernel obstruction.**
For `α : Ext Y Z n`, \(W_m\alpha=0\iff R\alpha=0\land mK\alpha=0\).

Source: derived here.
-/
theorem sourceWeighted_zero_iff (m : ℤ) (α : Ext.{w} Y Z n) :
    sourceWeighted r n Z m α = 0 ↔
      sourceRestriction r n Z α = 0 ∧ m • sourceKernelPart r n Z α = 0 := by
  rw [sourceSplitEquiv_zero_iff, sourceRestriction_weighted, sourceKernelPart_weighted]

/-- **The weighted map acts by the actual integer scalar on a pure kernel class.**
For `k : ker R_n(Z)`, \(W_m(k.val)=(mk).val\).

Source: derived here.
-/
theorem sourceWeighted_kernel (m : ℤ) (k : sourceKernel r n Z) :
    sourceWeighted r n Z m k.val = (m • k).val := by
  rw [sourceWeighted_apply, k.property, map_zero, sourceKernelPart_kernel, zero_add]
  rfl

/-- **The weighted map is injective precisely when multiplication on its kernel is.**
For `m : ℤ`, \(W_m\) is injective iff \(mk=0\Rightarrow k=0\) on the original kernel.

Source: derived here.
-/
theorem sourceWeighted_injective_iff (m : ℤ) :
    Function.Injective (sourceWeighted r n Z m) ↔
      ∀ k : sourceKernel r n Z, m • k = 0 → k = 0 := by
  constructor
  · intro h k hk
    apply Subtype.ext
    apply h
    rw [sourceWeighted_kernel, hk, map_zero]
    rfl
  · intro h α β hab
    have hz : sourceWeighted r n Z m (α - β) = 0 := by
      rw [map_sub, hab, sub_self]
    obtain ⟨hR, hK⟩ := (sourceWeighted_zero_iff r n m (α - β)).1 hz
    exact sub_eq_zero.mp ((sourceSplitEquiv_zero_iff r n (α - β)).2 ⟨hR, h _ hK⟩)

/-- **Surjectivity of the original weighted map is precisely kernel scalar surjectivity.**
For `m : ℤ`, \(W_m\) is onto iff every `k : ker R_n(Z)` is \(ml\) for some actual kernel `l`.

Source: derived here.
-/
theorem sourceWeighted_surjective_iff (m : ℤ) :
    Function.Surjective (sourceWeighted r n Z m) ↔
      ∀ k : sourceKernel r n Z, ∃ l : sourceKernel r n Z, m • l = k := by
  constructor
  · intro h k
    obtain ⟨α, hα⟩ := h k.val
    refine ⟨sourceKernelPart r n Z α, ?_⟩
    have hk := congrArg (sourceKernelPart r n Z) hα
    simpa only [sourceKernelPart_weighted, sourceKernelPart_kernel] using hk
  · intro h α
    obtain ⟨k, hk⟩ := h (sourceKernelPart r n Z α)
    refine ⟨sourceExtension r n Z (sourceRestriction r n Z α) + k.val, ?_⟩
    simp only [sourceWeighted_apply, map_add, sourceRestriction_extension, k.property,
      add_zero, sourceKernelPart_extension, sourceKernelPart_kernel, zero_add]
    change sourceExtension r n Z (sourceRestriction r n Z α) + (m • k).val = α
    rw [hk]
    exact (sourceKernelPart_decomposition r n α).symm

/-- **Multiplication of original integer weights is composition of weighted maps.**
For `m,l : ℤ` and `α : Ext Y Z n`, \(W_m(W_l\alpha)=W_{ml}\alpha\).

Source: derived here.
-/
theorem sourceWeighted_mul (m l : ℤ) (α : Ext.{w} Y Z n) :
    sourceWeighted r n Z m (sourceWeighted r n Z l α) = sourceWeighted r n Z (m * l) α := by
  apply (sourceSplitEquiv r n Z).injective
  simp only [sourceSplitEquiv_apply, sourceRestriction_weighted, sourceKernelPart_weighted,
    mul_smul]

/-- **Weight minus one is an actual involution on the original Ext group.**
For `α : Ext Y Z n`, \(W_{-1}(W_{-1}\alpha)=\alpha\).

Source: derived here.
-/
theorem sourceWeighted_neg_one_involutive (α : Ext.{w} Y Z n) :
    sourceWeighted r n Z (-1) (sourceWeighted r n Z (-1) α) = α := by
  apply (sourceSplitEquiv r n Z).injective
  simp only [sourceSplitEquiv_apply, sourceRestriction_weighted, sourceKernelPart_weighted,
    neg_one_zsmul, neg_neg]

/-- **Weight one is the original identity map in every native Ext degree.**
For `α : Ext Y Z n`, \(W_1\alpha=\alpha\).

Source: derived here.
-/
@[simp]
theorem sourceWeighted_one (α : Ext.{w} Y Z n) : sourceWeighted r n Z 1 α = α := by
  rw [sourceWeighted_apply, one_zsmul]
  exact (sourceKernelPart_decomposition r n α).symm

/-- **Weight zero is the original split projector.**
For `α : Ext Y Z n`, \(W_0\alpha=E(R\alpha)\).

Source: derived here.
-/
@[simp]
theorem sourceWeighted_zero (α : Ext.{w} Y Z n) :
    sourceWeighted r n Z 0 α = sourceExtension r n Z (sourceRestriction r n Z α) := by
  rw [sourceWeighted_apply, zero_zsmul, add_zero]

end CategoryTheory.Abelian.Ext
