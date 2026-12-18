/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.DegreewiseSplitConnectingNaturality

/-!
# Actual finite coefficient homology exact pairs around a nonzero connecting map

Let \(S\) have actual degreewise native splittings and actual splittings of
its three source complexes. For additive \(F:C\to D\), retain the original
coefficient homology maps \(F(H_i(S.f)),F(H_i(S.g))\) and the actual
coefficient connecting readout \(d_{F,i,j}\).

The canonical native term comparisons identify the three adjacent finite
pairs with the native homology exact pairs of the actual mapped short exact
sequence. Thus each coefficient pair is exact, without global exactness of
\(F\) and without a proposed \(F(\delta_S)\) comparison. Their zero
composites are equalities of the original native coefficient maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {S : ShortComplex (HomologicalComplex C c)}

/-- **The actual connecting readout preserves its input canonical comparison.**
For degreewise split \(S\), outer splittings \(s_1,s_3\), additive \(F\),
and \(c(i,j)\), the original comparison satisfies
\(d_{F,i,j}(s_3.\mathrm{mapHomologyIso}_{F,i})
=(s_1.\mathrm{mapHomologyIso}_{F,j})\delta_F\).

Source: derived here. -/
@[reassoc]
theorem degreewiseSplitCoefficientConnecting_input
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    (s₃.mapHomologyIso F i).hom ≫ degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij =
      (mappedDegreewiseSplitShortExact t F).δ i j hij ≫ (s₁.mapHomologyIso F j).hom := by
  unfold degreewiseSplitCoefficientConnecting
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **The original coefficient right homology arrow is killed by the actual connecting readout.**
For abelian \(C,D\), actual degreewise split \(S\), term splittings \(s_j\),
additive \(F\), and \(c(i,j)\), one has
\(d_{F,i,j}\circ F(H_i(S.g))=0\), using the original native coefficient arrow.

Source: derived here. -/
@[reassoc]
theorem degreewiseSplitCoefficientConnecting_right_zero
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    F.map (homologyMap S.g i) ≫ degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij = 0 := by
  apply (cancel_epi (s₂.mapHomologyIso F i).hom).mp
  calc
    _ = ((s₂.mapHomologyIso F i).hom ≫ F.map (homologyMap S.g i)) ≫
        degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij := by rw [Category.assoc]
    _ = (homologyMap ((F.mapHomologicalComplex c).map S.g) i ≫
        (s₃.mapHomologyIso F i).hom) ≫
          degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij := by
      rw [← Splitting.mapHomologyIso_naturality s₂ s₃ S.g F i]
    _ = homologyMap ((F.mapHomologicalComplex c).map S.g) i ≫
        ((mappedDegreewiseSplitShortExact t F).δ i j hij ≫ (s₁.mapHomologyIso F j).hom) := by
      rw [Category.assoc, degreewiseSplitCoefficientConnecting_input]
    _ = 0 := by rw [← Category.assoc, ShortComplex.ShortExact.comp_δ, zero_comp]
    _ = (s₂.mapHomologyIso F i).hom ≫ 0 := by rw [comp_zero]

/-- **The actual connecting readout is killed by the original coefficient left homology arrow.**
For the same original split-object and degreewise data, one has
\(F(H_j(S.f))\circ d_{F,i,j}=0\). Both arrows are the original native coefficient maps.

Source: derived here. -/
@[reassoc]
theorem degreewiseSplitCoefficientConnecting_left_zero
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij ≫ F.map (homologyMap S.f j) = 0 := by
  apply (cancel_epi (s₃.mapHomologyIso F i).hom).mp
  rw [← Category.assoc, degreewiseSplitCoefficientConnecting_input, Category.assoc,
    ← Splitting.mapHomologyIso_naturality s₁ s₂ S.f F j, ← Category.assoc,
    ShortComplex.ShortExact.δ_comp, zero_comp, comp_zero]

/-- **The original middle coefficient homology pair is actually exact.**
Let \(C,D\) be abelian, let \(S\) have actual degreewise and term splittings,
and let \(F:C\to D\) be additive. The pair
\(F(H_i(S.X_1))\to F(H_i(S.X_2))\to F(H_i(S.X_3))\) is exact in \(D\).
The canonical terms identify it with the native mapped homology pair.

Source: derived here. -/
theorem degreewiseSplitCoefficientHomology_middle_exact
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i : I) :
    (ShortComplex.mk (F.map (homologyMap S.f i)) (F.map (homologyMap S.g i))
      (by rw [← F.map_comp, ← homologyMap_comp, S.zero, homologyMap_zero, F.map_zero])).Exact := by
  let e := ShortComplex.isoMk (s₁.mapHomologyIso F i) (s₂.mapHomologyIso F i)
    (s₃.mapHomologyIso F i)
    (Splitting.mapHomologyIso_naturality s₁ s₂ S.f F i).symm
    (Splitting.mapHomologyIso_naturality s₂ s₃ S.g F i).symm
  exact ShortComplex.exact_of_iso e ((mappedDegreewiseSplitShortExact t F).homology_exact₂ i)

/-- **The finite coefficient pair ending at the actual connecting readout is exact.**
For original \(S,t,s_j,F\) and \(c(i,j)\), the pair
\(F(H_i(S.X_2))\xrightarrow{F(H_i(S.g))}F(H_i(S.X_3))
\xrightarrow{d_{F,i,j}}F(H_j(S.X_1))\) is exact. The native mapped
long-exact pair supplies the result through the original canonical isomorphisms.

Source: derived here. -/
theorem degreewiseSplitCoefficientHomology_right_exact
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    (ShortComplex.mk (F.map (homologyMap S.g i))
      (degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij)
      (degreewiseSplitCoefficientConnecting_right_zero t s₁ s₂ s₃ F i j hij)).Exact := by
  let e := ShortComplex.isoMk (s₂.mapHomologyIso F i) (s₃.mapHomologyIso F i)
    (s₁.mapHomologyIso F j)
    (Splitting.mapHomologyIso_naturality s₂ s₃ S.g F i).symm
    (degreewiseSplitCoefficientConnecting_input t s₁ s₃ F i j hij)
  exact ShortComplex.exact_of_iso e ((mappedDegreewiseSplitShortExact t F).homology_exact₃ i j hij)

/-- **The finite coefficient pair starting at the actual connecting readout is exact.**
For original \(S,t,s_j,F\) and \(c(i,j)\), the pair
\(F(H_i(S.X_3))\xrightarrow{d_{F,i,j}}F(H_j(S.X_1))
\xrightarrow{F(H_j(S.f))}F(H_j(S.X_2))\) is exact. The arrows retain the
actual mapped connecting map and original coefficient homology maps.

Source: derived here. -/
theorem degreewiseSplitCoefficientHomology_left_exact
    (t : ∀ k, (S.map (HomologicalComplex.eval C c k)).Splitting)
    (s₁ : Splitting S.X₁) (s₂ : Splitting S.X₂) (s₃ : Splitting S.X₃)
    (F : C ⥤ D) [F.Additive] (i j : I) (hij : c.Rel i j) :
    (ShortComplex.mk (degreewiseSplitCoefficientConnecting t s₁ s₃ F i j hij)
      (F.map (homologyMap S.f j))
      (degreewiseSplitCoefficientConnecting_left_zero t s₁ s₂ s₃ F i j hij)).Exact := by
  let e := ShortComplex.isoMk (s₃.mapHomologyIso F i) (s₁.mapHomologyIso F j)
    (s₂.mapHomologyIso F j)
    (degreewiseSplitCoefficientConnecting_input t s₁ s₃ F i j hij)
    (Splitting.mapHomologyIso_naturality s₁ s₂ S.f F j).symm
  exact ShortComplex.exact_of_iso e ((mappedDegreewiseSplitShortExact t F).homology_exact₁ i j hij)

end HomologicalComplex
