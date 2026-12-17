/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# An actual mapping-cone cocycle realizes the positive primitive boundary

Let $E=(E_1\xrightarrow{f}E_2\xrightarrow{g}E_3)$ be a short complex of cochain complexes
in an abelian category. For a cocycle $c_1:K\to E_1$ of degree $n+1$ and a cochain
$c_2:K\to E_2$ of degree $n$, assume $d(c_2)=c_1;f$. If $c_2;g$ is the cocycle $c_3$,
the existing native cone lift from $-c_1,c_2$ gives a cocycle $z:K\to\operatorname{Cone}(f)$.

Its image under the actual cone-to-$E_3$ map is $c_3$. The native cone triangle uses
$-\mathrm{fst}$, so its connecting image is the positive original cocycle $c_1$.
These are literal cocycle identities, without an expected connecting equation or Iso input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

universe u v w

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **The native cone lift realizes both actual cocycle primitives with the positive boundary.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$.
For $E=(E_1\xrightarrow{f}E_2\xrightarrow{g}E_3)$ in integer cochain complexes,
$K\in\operatorname{Cochain}(C,\mathbb Z)$ and $n:\mathbb Z$, take
$c_1\in Z^{n+1}\operatorname{Hom}(K,E_1)$, $c_2\in\operatorname{Hom}^n(K,E_2)$ and
$c_3\in Z^n\operatorname{Hom}(K,E_3)$ with $d(c_2)=c_1;f$ and $c_2;g=c_3$.
There is $z\in Z^n\operatorname{Hom}(K,\operatorname{Cone}(f))$ satisfying
$z;\operatorname{desc}(E)=c_3$ and $z;(-\mathrm{fst}_f)=c_1$.
The second equation uses the native cone triangle's original sign convention.

Source: derived here. -/
lemma mappingConePrimitive_positive_boundary
    (E : ShortComplex (CochainComplex C ℤ)) {K : CochainComplex C ℤ} (n : ℤ)
    (c₁ : Cocycle K E.X₁ (n + 1)) (c₂ : Cochain K E.X₂ n) (c₃ : Cocycle K E.X₃ n)
    (hδ : δ n (n + 1) c₂ = c₁.1.comp (Cochain.ofHom E.f) (add_zero (n + 1)))
    (hg : c₂.comp (Cochain.ofHom E.g) (add_zero n) = c₃.1) :
    ∃ z : Cocycle K (mappingCone E.f) n,
      z.postcomp (mappingCone.descShortComplex E) = c₃ ∧
        z.comp (-mappingCone.fst E.f) rfl = c₁ := by
  have hz : δ n (n + 1) c₂ +
      (-c₁).1.comp (Cochain.ofHom E.f) (add_zero (n + 1)) = 0 := by
    simp only [Cocycle.coe_neg, Cochain.neg_comp, hδ, add_neg_cancel]
  let z := mappingCone.liftCocycle E.f (-c₁) c₂ rfl hz
  refine ⟨z, ?_, ?_⟩
  · apply Subtype.ext
    change (mappingCone.liftCochain E.f (-c₁.1) c₂ rfl).comp
      (Cochain.ofHom (mappingCone.descShortComplex E)) (add_zero n) = c₃.1
    rw [mappingCone.descShortComplex, mappingCone.ofHom_desc,
      mappingCone.liftCochain_descCochain, Cochain.comp_zero, zero_add]
    exact hg
  · apply Subtype.ext
    change (mappingCone.liftCochain E.f (-c₁.1) c₂ rfl).comp
      (-(mappingCone.fst E.f).1) rfl = c₁.1
    rw [Cochain.comp_neg, mappingCone.liftCochain_fst, neg_neg]


/-- **The same actual cone primitive gives the native shifted triangle boundary.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$.
Let $E=(E_1\xrightarrow{f}E_2\xrightarrow{g}E_3)$ be a short complex of integer
cochain complexes, $K\in\operatorname{Cochain}(C,\mathbb Z)$ and $n:\mathbb Z$.
Take $c_1\in Z^{n+1}\operatorname{Hom}(K,E_1)$,
$c_2\in\operatorname{Hom}^{n}(K,E_2)$ and $c_3\in Z^n\operatorname{Hom}(K,E_3)$
with $d(c_2)=c_1;f$ and $c_2;g=c_3$. Write
$\widehat c_i$ for the native cocycle-to-shifted-morphism reader.
There is $z:K\to\operatorname{Cone}(f)[n]$ with
$z;\operatorname{desc}(E)[n]=\widehat c_3$ and
$z;\partial_{\operatorname{Cone}(f)}=\widehat c_1$ in native shifted composition.
The cone triangle's $-\mathrm{fst}$ convention produces the positive $c_1$.

Source: derived here. -/
lemma mappingConePrimitive_positive_shifted_boundary
    (E : ShortComplex (CochainComplex C ℤ)) {K : CochainComplex C ℤ} (n : ℤ)
    (c₁ : Cocycle K E.X₁ (n + 1)) (c₂ : Cochain K E.X₂ n) (c₃ : Cocycle K E.X₃ n)
    (hδ : δ n (n + 1) c₂ = c₁.1.comp (Cochain.ofHom E.f) (add_zero (n + 1)))
    (hg : c₂.comp (Cochain.ofHom E.g) (add_zero n) = c₃.1) :
    ∃ z : K ⟶ (mappingCone E.f)⟦n⟧,
      z ≫ (mappingCone.descShortComplex E)⟦n⟧' = Cocycle.equivHomShift.symm c₃ ∧
        ShiftedHom.comp z (mappingCone.triangle E.f).mor₃ (by omega) =
          Cocycle.equivHomShift.symm c₁ := by
  obtain ⟨z, hz₃, hz₁⟩ := mappingConePrimitive_positive_boundary E n c₁ c₂ c₃ hδ hg
  refine ⟨Cocycle.equivHomShift.symm z, ?_, ?_⟩
  · exact (Cocycle.equivHomShift_symm_postcomp z (mappingCone.descShortComplex E)).symm.trans
      (congrArg Cocycle.equivHomShift.symm hz₃)
  · change ShiftedHom.comp (Cocycle.equivHomShift.symm z)
        (Cocycle.equivHomShift.symm (-mappingCone.fst E.f)) (by omega) = _
    have hc := Cocycle.shiftedHomComp_equivHomShift_symm (-mappingCone.fst E.f)
      (Cocycle.equivHomShift.symm z) (show 1 + n = n + 1 by omega)
    have hc' : ShiftedHom.comp (Cocycle.equivHomShift.symm z)
        (Cocycle.equivHomShift.symm (-mappingCone.fst E.f)) (by omega) =
      Cocycle.equivHomShift.symm (z.comp (-mappingCone.fst E.f) rfl) := by
      simpa only [AddEquiv.apply_symm_apply] using hc
    exact hc'.trans (congrArg Cocycle.equivHomShift.symm hz₁)


section DerivedCategory

variable [HasDerivedCategory.{w} C]

/-- **The actual derived-category connecting map sends the lifted cocycle to its primitive.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and
$\mathrm{HasDerivedCategory}^{w}\ C$. Let $E$ be short exact, $K$ a cochain complex,
$n:\mathbb Z$, $c_1\in Z^{n+1}\operatorname{Hom}(K,E_1)$,
$c_2\in\operatorname{Hom}^{n}(K,E_2)$ and $c_3\in Z^n\operatorname{Hom}(K,E_3)$
with $d(c_2)=c_1;E.f$ and $c_2;E.g=c_3$. Write $Q$ for native localization and
$Q\widehat c_i$ for its native shifted-morphism reader. Then
$Q\widehat c_3;\partial_E=Q\widehat c_1$ in native shifted composition.
The actual cochain cone lift and the native cone projection characteristic earn this law.

Source: derived here. -/
lemma mappingConePrimitive_derived_positive_boundary
    (E : ShortComplex (CochainComplex C ℤ)) (hE : E.ShortExact)
    {K : CochainComplex C ℤ} (n : ℤ)
    (c₁ : Cocycle K E.X₁ (n + 1)) (c₂ : Cochain K E.X₂ n) (c₃ : Cocycle K E.X₃ n)
    (hδ : δ n (n + 1) c₂ = c₁.1.comp (Cochain.ofHom E.f) (add_zero (n + 1)))
    (hg : c₂.comp (Cochain.ofHom E.g) (add_zero n) = c₃.1) :
    ShiftedHom.comp
      (ShiftedHom.map (Cocycle.equivHomShift.symm c₃) CategoryTheory.DerivedCategory.Q)
      (CategoryTheory.DerivedCategory.triangleOfSESδ hE) (by omega) =
    ShiftedHom.map (Cocycle.equivHomShift.symm c₁) CategoryTheory.DerivedCategory.Q := by
  obtain ⟨z, hz₃, hz₁⟩ := mappingConePrimitive_positive_shifted_boundary E n c₁ c₂ c₃ hδ hg
  let Q := CategoryTheory.DerivedCategory.Q (C := C)
  let p := Q.map (mappingCone.descShortComplex E)
  let zQ := ShiftedHom.map z Q
  let d := CategoryTheory.DerivedCategory.triangleOfSESδ hE
  have h₃ : ShiftedHom.comp zQ (ShiftedHom.mk₀ 0 rfl p) (by omega) =
      ShiftedHom.map (Cocycle.equivHomShift.symm c₃) Q := by
    have h := (ShiftedHom.comp_mk₀ z 0 rfl (mappingCone.descShortComplex E)).trans hz₃
    simpa only [ShiftedHom.map_comp, ShiftedHom.map_mk₀] using
      congrArg (fun f => ShiftedHom.map f Q) h
  have h₁ : ShiftedHom.comp zQ (ShiftedHom.map (mappingCone.triangle E.f).mor₃ Q)
      (by omega) = ShiftedHom.map (Cocycle.equivHomShift.symm c₁) Q := by
    simpa only [ShiftedHom.map_comp] using congrArg (fun f => ShiftedHom.map f Q) hz₁
  have hd : ShiftedHom.comp (ShiftedHom.mk₀ 0 rfl p) d (add_zero 1) =
      ShiftedHom.map (mappingCone.triangle E.f).mor₃ Q := by
    rw [ShiftedHom.mk₀_comp]
    exact CategoryTheory.DerivedCategory.descShortComplex_triangleOfSESδ hE
  change ShiftedHom.comp (ShiftedHom.map (Cocycle.equivHomShift.symm c₃) Q) d (by omega) = _
  calc
    _ = ShiftedHom.comp (ShiftedHom.comp zQ (ShiftedHom.mk₀ 0 rfl p) (by omega)) d
        (by omega) := by rw [h₃]
    _ = ShiftedHom.comp zQ (ShiftedHom.comp (ShiftedHom.mk₀ 0 rfl p) d (add_zero 1))
        (by omega) := ShiftedHom.comp_assoc _ _ _ (by omega) (by omega) (by omega)
    _ = ShiftedHom.comp zQ (ShiftedHom.map (mappingCone.triangle E.f).mor₃ Q)
        (by omega) := by rw [hd]
    _ = _ := h₁

end DerivedCategory

end CochainComplex
