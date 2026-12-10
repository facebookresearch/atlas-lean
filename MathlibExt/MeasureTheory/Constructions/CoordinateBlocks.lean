/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Concatenation of finite coordinate blocks and product measures

Use the coordinate map that puts the first block before the second, rather than an unspecified
isomorphism of spaces. The proof factors it through functions on a disjoint union of index sets.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {A : Type*} {m n : ℕ}

private def appendEquiv (A : Type*) [MeasurableSpace A] (m n : ℕ) :
    ((Fin m → A) × (Fin n → A)) ≃ᵐ (Fin (m + n) → A) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ A)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) ↦ A) finSumFinEquiv)

private lemma appendEquiv_coe [MeasurableSpace A] :
    ⇑(appendEquiv A m n) = fun z ↦ Fin.append z.1 z.2 := by
  funext z i
  let g := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ A)).symm z
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (m + n) ↦ A)
      finSumFinEquiv g (Sum.inl j)
  · rw [Fin.append_right]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (m + n) ↦ A)
      finSumFinEquiv g (Sum.inr j)

/-- **Product measurability under concatenation of coordinate blocks.** Let $A$ be a measurable
space and $m,n\ge0$. Write $J(x,y)$ for the $(m+n)$-tuple obtained by appending $y\in A^n$ to
$x\in A^m$. For any $S\subseteq A^m\times A^n$, $J(S)$ is measurable in $A^{m+n}$ if and only
if $S$ is measurable in $A^m\times A^n$, with product σ-algebras throughout.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5C, result 5.39,
p. 138, https://measure.axler.net/; the source identifies the Euclidean Borel σ-algebras;
the version for an arbitrary coordinate space and empty blocks is derived here. -/
theorem measurableSet_image_finAppend_iff [MeasurableSpace A]
    {S : Set ((Fin m → A) × (Fin n → A))} :
    MeasurableSet ((fun z ↦ Fin.append z.1 z.2) '' S) ↔ MeasurableSet S := by
  rw [← appendEquiv_coe]
  exact (appendEquiv A m n).measurableSet_image

private lemma appendEquiv_preserving [MeasureSpace A] [SigmaFinite (volume : Measure A)] :
    MeasurePreserving (appendEquiv A m n) :=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n ↦ A)).trans
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + n) ↦ A) finSumFinEquiv)

/-- **Concatenation preserves product measure.** For a σ-finite measure $\mu$ on $A$ and
$m,n\ge0$, the coordinate concatenation $J:A^m\times A^n\to A^{m+n}$ is measurable and
pushes $\mu^{\otimes m}\times\mu^{\otimes n}$ forward to $\mu^{\otimes(m+n)}$. A power
with no coordinates is the one-point probability space.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5C, Definition 5.40
and the grouping of factors following it, p. 139, https://measure.axler.net/; the source
uses Lebesgue measure and positive dimensions. The σ-finite version is derived here. -/
theorem volumePreserving_finAppend (A : Type*) [MeasureSpace A] [SigmaFinite (volume : Measure A)]
    (m n : ℕ) : MeasurePreserving (fun z : (Fin m → A) × (Fin n → A) ↦ Fin.append z.1 z.2) := by
  rw [← appendEquiv_coe]
  exact appendEquiv_preserving

/-- **Outer measure of the image of a set of coordinate pairs.** Let $\mu$ be σ-finite on
$A$ and let $m,n\ge0$. For a subset $S\subseteq A^m\times A^n$, its outer measure for the
product of the two coordinate-block measures equals the outer measure of its concatenated
image $J(S)$ for the $(m+n)$-fold product. No measurability of $S$ is assumed.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5C, discussion after
5.40, p. 139, https://measure.axler.net/; the arbitrary-set and σ-finite-coordinate form,
including empty blocks, is derived here from the product identity. -/
theorem volume_image_finAppend [MeasureSpace A] [SigmaFinite (volume : Measure A)]
    (S : Set ((Fin m → A) × (Fin n → A))) :
    volume ((fun z ↦ Fin.append z.1 z.2) '' S) = volume S := by
  rw [← appendEquiv_coe, ← (appendEquiv_preserving (A := A) (m := m) (n := n)).map_eq,
    (appendEquiv A m n).measurableEmbedding.map_apply, (appendEquiv A m n).injective.preimage_image]

/-- **Integration in two finite coordinate blocks.** Let $\mu$ be σ-finite on $A$, and let
$f:A^{m+n}\to[0,\infty]$ be measurable for the product σ-algebra, with $m,n\ge0$. Integrating
$f$ for the $(m+n)$-fold product gives the same result as integrating $f(J(x,y))$ first in
$y$ with the $n$-fold product and then in $x$ with the $m$-fold product. Here $J$ appends the
second tuple to the first.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5C, discussion after
5.40, p. 139, https://measure.axler.net/; Axler treats Lebesgue measure in positive Euclidean
dimensions. The σ-finite version, including empty blocks, is derived here using the coordinate
product identity and Tonelli's theorem. -/
theorem lintegral_finAppend [MeasureSpace A] [SigmaFinite (volume : Measure A)]
    (m n : ℕ) {f : (Fin (m + n) → A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ x : Fin m → A, ∫⁻ y : Fin n → A, f (Fin.append x y) := by
  have hp := volumePreserving_finAppend A m n
  rw [← hp.lintegral_comp hf]
  exact lintegral_prod _ (hf.comp hp.measurable).aemeasurable

end MeasureTheory
