/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Units.Equiv
public import MathlibExt.GroupTheory.TrivialCentreTwistedClassKourovka18Problem15

/-!
# Twisted conjugacy relation

We use the convention $x \sim_\varphi y$ if $\varphi(w)xw^{-1}=y$ for some $w$.
For carriers in `Type`, we construct the relation from the existing Kourovka 18.15
identity-class definition, which puts the automorphism on the other side.

## References

* Francesco Fournier-Facio, Harry Iveson, Armando Martino, Wagner Sgobbi and Peter Wong,
  "Property $R_\infty$ for groups with infinitely many ends", *Geometriae Dedicata* 220:25
  (2026), §2.1, Definition 2.1.1 and Lemmas 2.1.2 and 2.1.4.
  https://doi.org/10.1007/s10711-026-01078-x
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TwistedConjugacy

open TrivialCentreTwistedClassKourovka18Problem15Wanted (twistedUnitClass)

variable {G : Type} [Group G]

private theorem mem_twistedUnitClass_iff (φ : MulAut G) (x y : G) :
    y⁻¹ * x ∈ twistedUnitClass (φ.trans (MulAut.conj x⁻¹)) ↔
      ∃ w : G, φ w * x * w⁻¹ = y := by
  have displ (z : G) :
      z⁻¹ * (φ.trans (MulAut.conj x⁻¹)) z = (φ z⁻¹ * x * (z⁻¹)⁻¹)⁻¹ * x := by
    simp [mul_assoc]
  change (∃ z : G, z⁻¹ * (φ.trans (MulAut.conj x⁻¹)) z = y⁻¹ * x) ↔ _
  simp only [displ, mul_left_inj, inv_inj]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z⁻¹, hz⟩
  · rintro ⟨w, hw⟩
    exact ⟨w⁻¹, by simpa only [inv_inv] using hw⟩

/-- **Twisted conjugacy setoid.** For an automorphism $\varphi$ of a group $G$ in `Type`,
$x$ and $y$ are equivalent if $\varphi(w)xw^{-1}=y$ for some $w\in G$.
In terms of the Kourovka identity-class convention, this says that $y^{-1}x$ lies in
$[1]_{\operatorname{conj}_{x^{-1}}\circ\varphi}$.

Source: Fournier-Facio, Iveson, Martino, Sgobbi and Wong, Definition 2.1.1 and Lemma 2.1.2.
-/
def twistedConjugacySetoid (φ : MulAut G) : Setoid G where
  r x y := y⁻¹ * x ∈ twistedUnitClass (φ.trans (MulAut.conj x⁻¹))
  iseqv := by
    constructor
    · intro x
      exact (mem_twistedUnitClass_iff φ x x).2 ⟨1, by simp⟩
    · intro x y h
      obtain ⟨w, rfl⟩ := (mem_twistedUnitClass_iff φ x y).1 h
      exact (mem_twistedUnitClass_iff φ _ _).2 ⟨w⁻¹, by simp [mul_assoc]⟩
    · intro x y z hxy hyz
      obtain ⟨w, rfl⟩ := (mem_twistedUnitClass_iff φ x y).1 hxy
      obtain ⟨v, rfl⟩ := (mem_twistedUnitClass_iff φ _ z).1 hyz
      exact (mem_twistedUnitClass_iff φ _ _).2 ⟨v * w, by simp [mul_assoc]⟩

/-- **Equality of twisted conjugacy classes.** The classes of $x$ and $y$ under $\varphi$ agree
exactly when $\varphi(w)xw^{-1}=y$ for some $w\in G$. -/
theorem mk_eq_mk_iff (φ : MulAut G) (x y : G) :
    Quotient.mk (twistedConjugacySetoid φ) x = Quotient.mk (twistedConjugacySetoid φ) y ↔
      ∃ w : G, φ w * x * w⁻¹ = y :=
  ⟨fun h ↦ (mem_twistedUnitClass_iff φ x y).1 (Quotient.exact h),
    fun h ↦ Quotient.sound ((mem_twistedUnitClass_iff φ x y).2 h)⟩

/-- **Identity twisted class and the Kourovka convention.** The class of $y$ equals the class
of $1$ for $\varphi$ exactly when $y^{-1}$ lies in the Kourovka class $[1]_\varphi$. -/
theorem mk_one_eq_mk_iff_inv_mem (φ : MulAut G) (y : G) :
    Quotient.mk (twistedConjugacySetoid φ) 1 = Quotient.mk (twistedConjugacySetoid φ) y ↔
      y⁻¹ ∈ twistedUnitClass φ := by
  have h : φ.trans (MulAut.conj (1 : G)⁻¹) = φ := by
    ext x
    simp
  rw [mk_eq_mk_iff, ← mem_twistedUnitClass_iff φ 1 y, h, mul_one]

/-- **Class bijection after postcomposing by an inner automorphism.** Left multiplication
by $g$ induces a bijection from the $\varphi$-twisted classes to the classes for
$x\mapsto g\varphi(x)g^{-1}$ (Fournier-Facio, Iveson, Martino, Sgobbi and Wong, Lemma 2.1.4).
-/
def quotientEquivTransConj (φ : MulAut G) (g : G) :
    Quotient (twistedConjugacySetoid φ) ≃
      Quotient (twistedConjugacySetoid (φ.trans (MulAut.conj g))) :=
  Quotient.congr (Equiv.mulLeft g) fun x y ↦ by
    rw [← Quotient.eq, ← Quotient.eq, mk_eq_mk_iff, mk_eq_mk_iff]
    simp [MulAut.conj_apply, mul_assoc]

/-- **Image of a representative under the class bijection.** The class of $x$ for $\varphi$
maps to the class of $gx$ for $x\mapsto g\varphi(x)g^{-1}$. -/
theorem quotientEquivTransConj_mk (φ : MulAut G) (g x : G) :
    quotientEquivTransConj φ g (Quotient.mk (twistedConjugacySetoid φ) x) =
      Quotient.mk (twistedConjugacySetoid (φ.trans (MulAut.conj g))) (g * x) := by
  rw [quotientEquivTransConj, Quotient.congr_mk]
  rfl

end MathlibExt.GroupTheory.TwistedConjugacy
