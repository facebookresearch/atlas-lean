/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PeriodicShiftCharts
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Inverting the original negative-cyclic column map

The actual finite-pole periodic object in weight $p+1$ is isomorphic to
the two-degree shift of the object in weight $p$. The comparison is
obtained from the final successor-tail functor, the original pole-stage
charts and preservation of colimits by the native shift equivalence.

Its forward map is induced by the original column transitions. The map
from negative cyclic cochains commutes with the original column map.
Only the relevant sequential colimits are required; exact products and
vanishing of a derived limit are not hypotheses of this localization.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "S" => CochainComplex.shiftFunctor C (2 : ℤ)
local notation "T" q => periodicTower K ε q hc hs

local instance : S.IsEquivalence := by
  change (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (2 : ℤ)).IsEquivalence
  infer_instance

/-- **Original column morphism of the finite-pole towers.**

Let $C$ be preadditive with countable products and original closed square-zero mixed cochains.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$ and $T_p(r)=N_{p-r}[2r]$, with transition $t_{p,r}$ and
chart $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$. When colimits occur assume
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and $\operatorname{Per}_{p+1}$ exist; write
$\iota_{p,r}$ for their legs and $j_p:N_p\to\operatorname{Per}_p$ for the initial map. Let $U_p$
be the map induced by the original column tower and $c_p$ the comparison constructed from
successor finality and native shift addition. Here $S_2=(-)[2]$ is the native two-degree shift
and $u_p:N_{p+1}\to N_p[2]$ is the original completed column insertion.

The original morphism $\mathcal U_p:T_{p+1}\to S_2T_p$ has component $e_{p,r}t_{p+1,r}$,
advancing the original pole order once.

Source: derived here. -/
def periodicColumnTowerMap : T (p + 1) ⟶ T p ⋙ S :=
  sequentialAdvance (T (p + 1)) ≫ (periodicTailShiftIso K ε p hc hs).hom

/-- **Original stage formula for the periodic column morphism.**

Let $C$ be preadditive with countable products and original closed square-zero mixed cochains.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$ and $T_p(r)=N_{p-r}[2r]$, with transition $t_{p,r}$ and
chart $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$. When colimits occur assume
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and $\operatorname{Per}_{p+1}$ exist; write
$\iota_{p,r}$ for their legs and $j_p:N_p\to\operatorname{Per}_p$ for the initial map. Let $U_p$
be the map induced by the original column tower and $c_p$ the comparison constructed from
successor finality and native shift addition. Here $S_2=(-)[2]$ is the native two-degree shift
and $u_p:N_{p+1}\to N_p[2]$ is the original completed column insertion.

The component formula is $(\mathcal U_p)_r=e_{p,r}t_{p+1,r}$, the original column transition
followed by its native chart.

Source: derived here. -/
@[simp]
theorem periodicColumnTowerMap_app (r : ℕ) :
    (periodicColumnTowerMap K ε p hc hs).app r =
      periodicTransition K ε (p + 1) hc hs r ≫
        (periodicStageTailIso K ε p hc hs r).hom := by
  simp only [periodicColumnTowerMap, NatTrans.comp_app, sequentialAdvance,
    periodicTower_map_succ, periodicTailShiftIso_hom_app]

variable [HasColimit (T p)] [HasColimit (T (p + 1))]

/-- **Earned periodic two-degree isomorphism.**

Let $C$ be preadditive with countable products and original closed square-zero mixed cochains.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$ and $T_p(r)=N_{p-r}[2r]$, with transition $t_{p,r}$ and
chart $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$. When colimits occur assume
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and $\operatorname{Per}_{p+1}$ exist; write
$\iota_{p,r}$ for their legs and $j_p:N_p\to\operatorname{Per}_p$ for the initial map. Let $U_p$
be the map induced by the original column tower and $c_p$ the comparison constructed from
successor finality and native shift addition. Here $S_2=(-)[2]$ is the native two-degree shift
and $u_p:N_{p+1}\to N_p[2]$ is the original completed column insertion.

The earned comparison is $c_p:\operatorname{Per}_{p+1}\cong\operatorname{Per}_p[2]$, from
successor finality, original stage charts and shift preservation of colimits.

Source: derived here. -/
def periodicColumnIso : periodicComplex K ε (p + 1) hc hs ≅
    S.obj (periodicComplex K ε p hc hs) :=
  sequentialTailIso (T (p + 1)) ≪≫
    HasColimit.isoOfNatIso (periodicTailShiftIso K ε p hc hs) ≪≫
    (preservesColimitIso S (T p)).symm

/-- **Actual induced periodic column map.**

Let $C$ be preadditive with countable products and original closed square-zero mixed cochains.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$ and $T_p(r)=N_{p-r}[2r]$, with transition $t_{p,r}$ and
chart $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$. When colimits occur assume
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and $\operatorname{Per}_{p+1}$ exist; write
$\iota_{p,r}$ for their legs and $j_p:N_p\to\operatorname{Per}_p$ for the initial map. Let $U_p$
be the map induced by the original column tower and $c_p$ the comparison constructed from
successor finality and native shift addition. Here $S_2=(-)[2]$ is the native two-degree shift
and $u_p:N_{p+1}\to N_p[2]$ is the original completed column insertion.

The actual induced map is $U_p:\operatorname{Per}_{p+1}\to\operatorname{Per}_p[2]$, from
$\operatorname{colim}\mathcal U_p$ and the native shifted-colimit comparison.

Source: derived here. -/
def periodicColumnMap : periodicComplex K ε (p + 1) hc hs ⟶
    S.obj (periodicComplex K ε p hc hs) :=
  colimMap (periodicColumnTowerMap K ε p hc hs) ≫ colimit.post (T p) S

/-- **Original pole-stage readout of the induced column map.**

Let $C$ be preadditive with countable products and original closed square-zero mixed cochains.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$ and $T_p(r)=N_{p-r}[2r]$, with transition $t_{p,r}$ and
chart $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$. When colimits occur assume
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and $\operatorname{Per}_{p+1}$ exist; write
$\iota_{p,r}$ for their legs and $j_p:N_p\to\operatorname{Per}_p$ for the initial map. Let $U_p$
be the map induced by the original column tower and $c_p$ the comparison constructed from
successor finality and native shift addition. Here $S_2=(-)[2]$ is the native two-degree shift
and $u_p:N_{p+1}\to N_p[2]$ is the original completed column insertion.

The original stage readout is $U_p\iota_{p+1,r}=\iota_{p,r}[2]e_{p,r}t_{p+1,r}$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem periodicColumnMap_ι (r : ℕ) :
    colimit.ι (T (p + 1)) r ≫ periodicColumnMap K ε p hc hs =
      periodicTransition K ε (p + 1) hc hs r ≫
        (periodicStageTailIso K ε p hc hs r).hom ≫ S.map (colimit.ι (T p) r) := by
  simp only [periodicColumnMap, Category.assoc, ι_colimMap_assoc, colimit.ι_post,
    periodicColumnTowerMap_app]

/-- **Stage readout of the earned two-degree isomorphism.**

Let $C$ be preadditive with countable products and original closed square-zero mixed cochains.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$ and $T_p(r)=N_{p-r}[2r]$, with transition $t_{p,r}$ and
chart $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$. When colimits occur assume
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and $\operatorname{Per}_{p+1}$ exist; write
$\iota_{p,r}$ for their legs and $j_p:N_p\to\operatorname{Per}_p$ for the initial map. Let $U_p$
be the map induced by the original column tower and $c_p$ the comparison constructed from
successor finality and native shift addition. Here $S_2=(-)[2]$ is the native two-degree shift
and $u_p:N_{p+1}\to N_p[2]$ is the original completed column insertion.

The earned comparison has the same original readout:
$(c_p)_{\mathrm{hom}}\iota_{p+1,r}=\iota_{p,r}[2]e_{p,r}t_{p+1,r}$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem periodicColumnIso_hom_ι (r : ℕ) :
    colimit.ι (T (p + 1)) r ≫ (periodicColumnIso K ε p hc hs).hom =
      periodicTransition K ε (p + 1) hc hs r ≫
        (periodicStageTailIso K ε p hc hs r).hom ≫ S.map (colimit.ι (T p) r) := by
  simp only [periodicColumnIso, Iso.trans_hom, Category.assoc,
    sequentialTailIso_hom_ι_assoc, HasColimit.ι_isoOfNatIso_hom_assoc,
    ι_preservesColimitIso_inv, periodicTailShiftIso_hom_app, sequentialAdvance,
    periodicTower_map_succ]

/-- **Identification of the actual column map with the earned isomorphism.**

Let $C$ be preadditive with countable products and original closed square-zero mixed cochains.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$ and $T_p(r)=N_{p-r}[2r]$, with transition $t_{p,r}$ and
chart $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$. When colimits occur assume
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and $\operatorname{Per}_{p+1}$ exist; write
$\iota_{p,r}$ for their legs and $j_p:N_p\to\operatorname{Per}_p$ for the initial map. Let $U_p$
be the map induced by the original column tower and $c_p$ the comparison constructed from
successor finality and native shift addition. Here $S_2=(-)[2]$ is the native two-degree shift
and $u_p:N_{p+1}\to N_p[2]$ is the original completed column insertion.

The actual induced map equals the forward earned isomorphism, $U_p=(c_p)_{\mathrm{hom}}$, by its
original stage readouts.

Source: derived here. -/
theorem periodicColumnMap_eq_iso :
    periodicColumnMap K ε p hc hs = (periodicColumnIso K ε p hc hs).hom := by
  apply colimit.hom_ext
  intro r
  rw [periodicColumnMap_ι, periodicColumnIso_hom_ι]

/-- **Invertibility of the original column map on periodic cochains.**

Let $C$ be preadditive with countable products and original closed square-zero mixed cochains.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$ and $T_p(r)=N_{p-r}[2r]$, with transition $t_{p,r}$ and
chart $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$. When colimits occur assume
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and $\operatorname{Per}_{p+1}$ exist; write
$\iota_{p,r}$ for their legs and $j_p:N_p\to\operatorname{Per}_p$ for the initial map. Let $U_p$
be the map induced by the original column tower and $c_p$ the comparison constructed from
successor finality and native shift addition. Here $S_2=(-)[2]$ is the native two-degree shift
and $u_p:N_{p+1}\to N_p[2]$ is the original completed column insertion.

The original map $U_p:\operatorname{Per}_{p+1}\to\operatorname{Per}_p[2]$ is invertible, with
inverse supplied by the earned $c_p$.

Source: derived here. -/
instance periodicColumnMap_isIso : IsIso (periodicColumnMap K ε p hc hs) := by
  rw [periodicColumnMap_eq_iso]
  infer_instance

/-- **Original negative-to-periodic column square.**

Let $C$ be preadditive with countable products and original closed square-zero mixed cochains.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$ and $T_p(r)=N_{p-r}[2r]$, with transition $t_{p,r}$ and
chart $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$. When colimits occur assume
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and $\operatorname{Per}_{p+1}$ exist; write
$\iota_{p,r}$ for their legs and $j_p:N_p\to\operatorname{Per}_p$ for the initial map. Let $U_p$
be the map induced by the original column tower and $c_p$ the comparison constructed from
successor finality and native shift addition. Here $S_2=(-)[2]$ is the native two-degree shift
and $u_p:N_{p+1}\to N_p[2]$ is the original completed column insertion.

The original negative-to-periodic square is $U_pj_{p+1}=j_p[2]u_p$, retaining the original
completed column insertion.

Source: derived here. -/
@[reassoc]
theorem negativeToPeriodic_column :
    negativeToPeriodic K ε (p + 1) hc hs ≫ periodicColumnMap K ε p hc hs =
      weightedColumnShiftHom K ε hc hs p ≫ S.map (negativeToPeriodic K ε p hc hs) := by
  rw [negativeToPeriodic, Category.assoc, periodicColumnMap_ι]
  simpa only [negativeToPeriodic, Functor.map_comp, Category.assoc] using
    congrArg (fun f => f ≫ S.map (colimit.ι (T p) 0))
      (periodicInitial_column K ε p hc hs)

/-- **Original negative-to-periodic square through the inverse column map.**

Let $C$ be preadditive with countable products and original closed square-zero mixed cochains.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$ and $T_p(r)=N_{p-r}[2r]$, with transition $t_{p,r}$ and
chart $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$. When colimits occur assume
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and $\operatorname{Per}_{p+1}$ exist; write
$\iota_{p,r}$ for their legs and $j_p:N_p\to\operatorname{Per}_p$ for the initial map. Let $U_p$
be the map induced by the original column tower and $c_p$ the comparison constructed from
successor finality and native shift addition. Here $S_2=(-)[2]$ is the native two-degree shift
and $u_p:N_{p+1}\to N_p[2]$ is the original completed column insertion.

The inverse readout is $(c_p)^{-1}j_p[2]u_p=j_{p+1}$ with the original completed column and
initial maps.

Source: derived here. -/
@[reassoc]
theorem negativeToPeriodic_column_inverse :
    weightedColumnShiftHom K ε hc hs p ≫ S.map (negativeToPeriodic K ε p hc hs) ≫
        (periodicColumnIso K ε p hc hs).inv =
      negativeToPeriodic K ε (p + 1) hc hs := by
  rw [← Category.assoc, ← negativeToPeriodic_column, periodicColumnMap_eq_iso, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end CochainComplex.NegativeCyclic
