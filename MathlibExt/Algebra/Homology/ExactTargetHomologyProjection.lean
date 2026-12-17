/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# **Original cycle and homology projections through exact target coefficients**

Let $D,A$ be abelian and $E:D\to A$ additive and homology-preserving. The native
cycle and homology comparisons retain the original projections of every short
complex $S$: $\pi_{ES}\,;t_S=c_S\,;E(\pi_S)$. Here $c_S:Z(ES)\cong E(ZS)$ and
$t_S:H(ES)\cong E(HS)$ are the native comparison isomorphisms.

The proof uses the native canonical left-homology data and its mapped data.
This makes the projection law available without replacing the native kernel,
cokernel or homology choices, and applies to the degreewise short complexes of
every original homological complex.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uD vD uA vA

namespace CategoryTheory.ShortComplex

variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (S : ShortComplex D) (E : D ⥤ A) [E.Additive] [E.PreservesHomology]

/-- **Inverse exact target projection.** The same original native
projections also satisfy
$c_S^{-1}\,;\pi_{ES}=E(\pi_S)\,;t_S^{-1}$.

Source: derived here. -/
@[reassoc]
theorem mapCyclesIso_inv_homologyπ :
    (S.mapCyclesIso E).inv ≫ (S.map E).homologyπ =
      E.map S.homologyπ ≫ (S.mapHomologyIso E).inv := by
  apply (cancel_mono (S.mapHomologyIso E).hom).1
  simp only [Category.assoc, homologyπ_comp_mapHomologyIso_hom, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.ShortComplex
