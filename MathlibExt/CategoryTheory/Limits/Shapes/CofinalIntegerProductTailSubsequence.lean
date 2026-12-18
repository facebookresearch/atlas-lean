/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceCoefficientNaturality
public import MathlibExt.CategoryTheory.Limits.Shapes.CofinalIntegerProductTailRoos

/-!
# Actual cofinal product-tail restrictions and finite primitives

Composing a monotone cofinal integer cutoff with a monotone cofinal natural
index map preserves cofinality. The original cutoff tower is literally the
reindexed tower, so the product restriction and finite-defect comparison retain
its actual factors and zero-prepending maps. Its existing finite inverse then
supplies the normalized primitive compatibility equation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Cofinality of a composite integer cutoff.**
Let $c:\mathbb N\to\mathbb Z$ be monotone and cofinal, and let
$r:\mathbb N\to\mathbb N$ be cofinal. For every $s\in\mathbb Z$ there
is $n$ with $s<c(r(n))$. Repeated or sparse indices are allowed.

Source: derived here.
-/
theorem cutoff_comp_cofinal (c : ℕ → ℤ) (hc : Monotone c)
    (hcofinal : ∀ s : ℤ, ∃ n : ℕ, s < c n)
    (r : ℕ → ℕ) (hrcofinal : ∀ n : ℕ, ∃ m : ℕ, n ≤ r m) :
    ∀ s : ℤ, ∃ n : ℕ, s < (c ∘ r) n := by
  intro s
  obtain ⟨n, hn⟩ := hcofinal s
  obtain ⟨m, hm⟩ := hrcofinal n
  exact ⟨m, hn.trans_le (hc hm)⟩

/-- **Literal reindexing of an actual cutoff tower.**
For a family $A:\mathbb Z\to C$, monotone cutoff $c$ and monotone index $r$,
$r^{\mathrm{op}}\circ T_c=T_{c\circ r}$ as functors
$\mathbb N^{\mathrm{op}}\to C$. The zero-prepending maps are the original maps.

Source: derived here.
-/
theorem cutoffTower_reindex (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (r : ℕ → ℕ) (hr : Monotone r) :
    hr.functor.op ⋙ cofinalIntegerProductTailTower A c hc =
      cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr) := rfl

/-- **Original product restriction of a cofinal cutoff family.**
For $A,c,r$ as above, $R_r:P_{T_c}\to P_{T_{cr}}$ is the restriction to
actual selected cutoff factors. This is the general product restriction,
with the target tower equal to the original composite-cutoff tower.

Source: derived here.
-/
def cutoffProductRestriction (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (r : ℕ → ℕ) (hr : Monotone r) :
    sequentialProduct (cofinalIntegerProductTailTower A c hc) ⟶
      sequentialProduct (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr)) :=
  productRestriction hr.functor.op (cofinalIntegerProductTailTower A c hc)

/-- **Original integer factor selected by a cutoff restriction.**
For $A,c,r$, $n\in\mathbb N$ and $s\in\mathbb Z$,
$R_r;\pi_n;\mu_{c(r(n)),s}=\pi_{r(n)};\mu_{c(r(n)),s}$.
Both sides use the actual chosen product-tail factors, including zero coordinates.

Source: derived here.
-/
@[reassoc]
theorem cutoffProductRestriction_coordinate (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (r : ℕ → ℕ) (hr : Monotone r) (n : ℕ) (s : ℤ) :
    cutoffProductRestriction A c hc r hr ≫
        Pi.π (fun n : ℕ =>
          (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr)).obj (op n)) n ≫
        integerProductTailCoordinate A (c (r n)) s =
      Pi.π (fun n : ℕ => (cofinalIntegerProductTailTower A c hc).obj (op n)) (r n) ≫
        integerProductTailCoordinate A (c (r n)) s := by
  simpa only [cutoffProductRestriction, Category.assoc] using
    congrArg (fun f => f ≫ integerProductTailCoordinate A (c (r n)) s)
      (productRestriction_π hr.functor.op (cofinalIntegerProductTailTower A c hc) n)

/-- **Original finite-defect comparison of the cutoff restriction.**
For $A,c,r$, the map $Q_r:P_{T_c}\to P_{T_{cr}}$ sums the original
Roos defects between successive selected stages. It uses the same actual
integer-tail zero-prepending transitions.

Source: derived here.
-/
def cutoffDefectRestriction (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (r : ℕ → ℕ) (hr : Monotone r) :
    sequentialProduct (cofinalIntegerProductTailTower A c hc) ⟶
      sequentialProduct (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr)) :=
  defectRestriction r hr (cofinalIntegerProductTailTower A c hc)

/-- **Original cutoff difference square.**
For $A,c,r$, $D_{T_c};Q_r=R_r;D_{T_{cr}}$ on the actual product objects.
No equality of consecutive and sparse transition maps is assumed.

Source: derived here.
-/
@[reassoc]
theorem cutoffDifference_square (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (r : ℕ → ℕ) (hr : Monotone r) :
    sequentialDifference (cofinalIntegerProductTailTower A c hc) ≫
        cutoffDefectRestriction A c hc r hr =
      cutoffProductRestriction A c hc r hr ≫
        sequentialDifference (cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr)) :=
  difference_defectRestriction r hr (cofinalIntegerProductTailTower A c hc)

/-- **Normalized primitive compatibility of cofinal cutoff restrictions.**
Assume $c$ and $r$ are monotone and cofinal. Their existing finite Roos inverses
$I_c$ and $I_{cr}$ satisfy $I_c;R_r=Q_r;I_{cr}$.
This is earned from the actual difference square and both inverse equations.

Source: derived here.
-/
@[reassoc]
theorem cutoffInverse_restriction (A : ℤ → C) (c : ℕ → ℤ) (hc : Monotone c)
    (hcofinal : ∀ s : ℤ, ∃ n : ℕ, s < c n)
    (r : ℕ → ℕ) (hr : Monotone r)
    (hrcofinal : ∀ n : ℕ, ∃ m : ℕ, n ≤ r m) :
    cofinalIntegerProductTailRoosInverse A c hc hcofinal ≫
        cutoffProductRestriction A c hc r hr =
      cutoffDefectRestriction A c hc r hr ≫
        cofinalIntegerProductTailRoosInverse A (c ∘ r) (hc.comp hr)
          (cutoff_comp_cofinal c hc hcofinal r hrcofinal) := by
  let Tc := cofinalIntegerProductTailTower A c hc
  let Tr := cofinalIntegerProductTailTower A (c ∘ r) (hc.comp hr)
  let Ic := cofinalIntegerProductTailRoosInverse A c hc hcofinal
  let Ir := cofinalIntegerProductTailRoosInverse A (c ∘ r) (hc.comp hr)
    (cutoff_comp_cofinal c hc hcofinal r hrcofinal)
  have h : sequentialDifference Tc ≫ cutoffDefectRestriction A c hc r hr =
      cutoffProductRestriction A c hc r hr ≫ sequentialDifference Tr :=
    cutoffDifference_square A c hc r hr
  apply (cancel_mono (cofinalIntegerProductTailDifferenceIso A (c ∘ r) (hc.comp hr)
    (cutoff_comp_cofinal c hc hcofinal r hrcofinal)).hom).1
  change (Ic ≫ cutoffProductRestriction A c hc r hr) ≫ sequentialDifference Tr =
    (cutoffDefectRestriction A c hc r hr ≫ Ir) ≫ sequentialDifference Tr
  calc
    (Ic ≫ cutoffProductRestriction A c hc r hr) ≫ sequentialDifference Tr =
        Ic ≫ (sequentialDifference Tc ≫ cutoffDefectRestriction A c hc r hr) := by
      rw [Category.assoc, ← h]
    _ = (cutoffDefectRestriction A c hc r hr ≫ Ir) ≫ sequentialDifference Tr := by
      simp only [← Category.assoc, cofinalIntegerProductTailInverse_difference,
        Category.id_comp, Category.assoc]

end CategoryTheory.Limits.SequentialSubsequence
