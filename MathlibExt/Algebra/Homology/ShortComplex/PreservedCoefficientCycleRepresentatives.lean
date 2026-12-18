/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservedCoefficientHomologyKernelImage

/-!
# Actual cycle and homology representatives under native local preservation

Preserving the actual outgoing kernel maps its native universal lift to the
lift of the mapped original morphism. Preserving the actual boundary cokernel
then maps the original homology representative. The native homology projection
and chart characteristic identify this with the actual cycle projection, and
coefficient naturality retains the same original representative.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ShortComplex C} (h : S.LeftHomologyData)
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [h.IsPreservedBy F]
  {P : C} (f : P ⟶ S.X₂) (hf : f ≫ S.g = 0)

/-- **The actual preserved native kernel lift is the mapped original lift.**
Fix abelian $C,D$ with independent worlds, original $S$, selected native left
data $h$, zero-preserving $F$ preserving its outgoing kernel and boundary
cokernel, arbitrary original $P$, and $f:P\to S_2$ with $f;S.g=0$.
The mapped native lift satisfies $(Fh).\operatorname{liftK}(Ff)=F(h.\operatorname{liftK}(f))$.
Both actual lifts have the same composite with the preserved monic kernel
inclusion; its universal property proves equality without projectivity or global exactness.

Source: derived here. -/
lemma preservedCoefficient_liftK_map :
    (h.map F).liftK (F.map f) (by
        change F.map f ≫ F.map S.g = 0
        rw [← F.map_comp, hf, F.map_zero]) =
      F.map (h.liftK f hf) := by
  apply (cancel_mono (h.map F).i).1
  calc
    (h.map F).liftK (F.map f) (by
        change F.map f ≫ F.map S.g = 0
        rw [← F.map_comp, hf, F.map_zero]) ≫ (h.map F).i = F.map f :=
      (h.map F).liftK_i _ _
    _ = F.map (h.liftK f hf) ≫ (h.map F).i := by
      change F.map f = F.map (h.liftK f hf) ≫ F.map h.i
      rw [← F.map_comp, h.liftK_i]

/-- **The actual preserved native homology representative is the mapped original representative.**
For abelian $C,D$ with independent worlds, original $S$ and native left data $h$,
zero-preserving locally preserving $F$, arbitrary $P$ and original cycle
$f:P\to S_2$, one has $(Fh).\operatorname{liftH}(Ff)=F(h.\operatorname{liftH}(f))$.
The actual kernel-lift equality and mapped native quotient projection prove the
formula, without an expected cycle lift or global exactness.

Source: derived here. -/
lemma preservedCoefficient_liftH_map :
    (h.map F).liftH (F.map f) (by
        change F.map f ≫ F.map S.g = 0
        rw [← F.map_comp, hf, F.map_zero]) =
      F.map (h.liftH f hf) := by
  change (h.map F).liftK (F.map f) (by
      change F.map f ≫ F.map S.g = 0
      rw [← F.map_comp, hf, F.map_zero]) ≫ F.map h.π =
    F.map (h.liftK f hf ≫ h.π)
  rw [preservedCoefficient_liftK_map, F.map_comp]

/-- **The actual mapped cycle projection reads the mapped original native representative.**
Fix abelian $C,D$ with independent worlds, original $S$, native left data $h$,
zero-preserving $F$ preserving its actual kernel and boundary cokernel, arbitrary
$P$ and original cycle $f:P\to S_2$. Projecting the actual mapped cycle to
$H(SF)$ and applying the earned native chart equals $F(h.\operatorname{liftH}(f))$.
The existing native homology projection and cycle-chart characteristics identify
this exact representative without a new homology comparison factory.

Source: derived here. -/
lemma preservedCoefficient_cycle_projection_map :
    ((S.map F).liftCycles (F.map f) (by
        change F.map f ≫ F.map S.g = 0
        rw [← F.map_comp, hf, F.map_zero]) ≫ (S.map F).homologyπ) ≫
        (h.map F).homologyIso.hom = F.map (h.liftH f hf) := by
  rw [Category.assoc, LeftHomologyData.homologyπ_comp_homologyIso_hom,
    ← Category.assoc, LeftHomologyData.liftCycles_comp_cyclesIso_hom]
  exact preservedCoefficient_liftH_map h F f hf

variable (Φ Ψ : C ⥤ D) [Φ.PreservesZeroMorphisms] [Ψ.PreservesZeroMorphisms]
  [h.IsPreservedBy Φ] [h.IsPreservedBy Ψ] (τ : Φ ⟶ Ψ)

/-- **The original coefficient transformation retains the actual lifted homology representative.**
For abelian $C,D$ with independent worlds, original $S$ and native data $h$,
zero-preserving locally preserving $\Phi,\Psi$, actual $\tau:\Phi\to\Psi$,
arbitrary original $P$ and cycle $f:P\to S_2$, one has
$(\Phi h).\operatorname{liftH}(\Phi f);\tau_H=
\tau_P;(\Psi h).\operatorname{liftH}(\Psi f)$.
The two proved native representative-map formulas and naturality on the actual
original lift prove this coefficient square, without projectivity or global exactness.

Source: derived here. -/
lemma preservedCoefficient_liftH_natTrans :
    (h.map Φ).liftH (Φ.map f) (by
        change Φ.map f ≫ Φ.map S.g = 0
        rw [← Φ.map_comp, hf, Φ.map_zero]) ≫ τ.app h.H =
      τ.app P ≫ (h.map Ψ).liftH (Ψ.map f) (by
        change Ψ.map f ≫ Ψ.map S.g = 0
        rw [← Ψ.map_comp, hf, Ψ.map_zero]) := by
  rw [preservedCoefficient_liftH_map, preservedCoefficient_liftH_map]
  exact τ.naturality (h.liftH f hf)

end CategoryTheory.ShortComplex
