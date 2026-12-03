/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.FormalGroup.CoordinateChange

/-!
# Strict isomorphisms of formal group laws

A strict isomorphism is a homomorphism whose linear coefficient is one. In particular its
coordinate series is invertible under composition. The inverse series intertwines the laws in
reverse order and again has linear coefficient one.

## References

- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Definition A2.1.5.
-/

namespace FormalGroup

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

/-- A strict isomorphism of one-dimensional formal group laws is a homomorphism whose coordinate
series has linear coefficient one. -/
public structure StrictIso (F G : FormalGroup R) extends LawHom F G where
  /-- The linear coefficient is one. -/
  coeff_one : PowerSeries.coeff 1 series = 1

namespace StrictIso

/-- The same homomorphism as an isomorphism of laws, since its linear coefficient is a unit. -/
@[expose] public def toLawIso (u : StrictIso F G) : LawIso F G where
  toLawHom := u.toLawHom
  isUnit_coeff_one := u.coeff_one ▸ isUnit_one

private noncomputable def inverseSeries (u : StrictIso F G) : PowerSeries R :=
  u.series.substInvOfIsUnit u.toLawIso.isUnit_coeff_one

private lemma inverse_constantCoeff (u : StrictIso F G) :
    (inverseSeries u).constantCoeff = 0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit _ _

private lemma inverse_coeff_one (u : StrictIso F G) : (inverseSeries u).coeff 1 = 1 := by
  have hu : u.toLawIso.isUnit_coeff_one.unit = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec, Units.val_one]
    change PowerSeries.coeff 1 u.series = 1
    exact u.coeff_one
  calc
    _ = (↑(u.toLawIso.isUnit_coeff_one.unit⁻¹) : R) :=
      PowerSeries.coeff_one_substInvOfIsUnit u.series u.toLawIso.isUnit_coeff_one
    _ = 1 := by simp [hu]

private lemma subst_inverse (u : StrictIso F G) :
    u.series.subst (inverseSeries u) = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_right _ u.constantCoeff_series _

private lemma inverse_subst (u : StrictIso F G) :
    (inverseSeries u).subst u.series = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_left _ u.constantCoeff_series _

private noncomputable def coords (f : PowerSeries R) (i : Fin 2) : MvPowerSeries (Fin 2) R :=
  LawHom.substX i f

private lemma coords_constantCoeff {f : PowerSeries R} (hf : f.constantCoeff = 0) (i : Fin 2) :
    (coords f i).constantCoeff = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X _) _ hf

private lemma coords_hasSubst {f : PowerSeries R} (hf : f.constantCoeff = 0) :
    MvPowerSeries.HasSubst (coords f) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (coords_constantCoeff hf)

private lemma coords_vector (f : PowerSeries R) :
    (![LawHom.substX 0 f, LawHom.substX 1 f] : Fin 2 → MvPowerSeries (Fin 2) R) = coords f := by
  funext i
  fin_cases i <;> rfl

private lemma subst_after_series {a : MvPowerSeries (Fin 2) R}
    {b : Fin 2 → MvPowerSeries (Fin 2) R} (ha : PowerSeries.HasSubst a)
    (hb : MvPowerSeries.HasSubst b) (f : PowerSeries R) :
    (PowerSeries.subst a f).subst b = PowerSeries.subst (a.subst b) f := by
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply ha.const hb]
  rfl

private lemma inverse_comm (u : StrictIso F G) :
    PowerSeries.subst G.toPowerSeries (inverseSeries u) =
      F.toPowerSeries.subst
        ![LawHom.substX 0 (inverseSeries u), LawHom.substX 1 (inverseSeries u)] := by
  let v := inverseSeries u
  have hv : PowerSeries.HasSubst v :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (inverse_constantCoeff u)
  have hu : PowerSeries.HasSubst u.series :=
    PowerSeries.HasSubst.of_constantCoeff_zero' u.constantCoeff_series
  have hcv := coords_hasSubst (inverse_constantCoeff u)
  have hcu := coords_hasSubst u.constantCoeff_series
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  have atCoord (i : Fin 2) : (coords u.series i).subst (coords v) = MvPowerSeries.X i := by
    change (PowerSeries.subst (MvPowerSeries.X i) u.series).subst (coords v) = _
    rw [subst_after_series (PowerSeries.HasSubst.X i) hcv, MvPowerSeries.subst_X hcv]
    change PowerSeries.subst (PowerSeries.subst (MvPowerSeries.X i) v) u.series = _
    rw [← PowerSeries.subst_comp_subst_apply hv (PowerSeries.HasSubst.X i),
      subst_inverse u, PowerSeries.subst_X (PowerSeries.HasSubst.X i)]
  -- First substitute the inverse into each variable of the forward intertwining equation.
  let A := F.toPowerSeries.subst (coords v)
  have hFv : PowerSeries.subst A u.series = G.toPowerSeries := by
    have hAt : (fun i => MvPowerSeries.subst (coords v) (coords u.series i)) =
        (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) R) := funext atCoord
    calc
      _ = MvPowerSeries.subst (coords v) (PowerSeries.subst F.toPowerSeries u.series) :=
        (subst_after_series hF hcv _).symm
      _ = MvPowerSeries.subst (coords v) (MvPowerSeries.subst (coords u.series) G.toPowerSeries) :=
        congrArg (MvPowerSeries.subst (coords v)) (u.comm.trans
          (congrArg (fun b => MvPowerSeries.subst b G.toPowerSeries) (coords_vector u.series)))
      _ = _ := by
        rw [MvPowerSeries.subst_comp_subst_apply hcu hcv, hAt,
          ← MvPowerSeries.map_algebraMap_eq_subst_X, Algebra.algebraMap_self, MvPowerSeries.map_id]
        rfl
  have hA : PowerSeries.HasSubst A := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    exact MvPowerSeries.constantCoeff_subst_eq_zero hcv
      (coords_constantCoeff (inverse_constantCoeff u)) F.zero_constantCoeff
  -- Then cancel the forward coordinate by applying its compositional inverse.
  change PowerSeries.subst G.toPowerSeries v = _
  calc
    _ = PowerSeries.subst (PowerSeries.subst A u.series) v :=
      congrArg (fun z => PowerSeries.subst z v) hFv.symm
    _ = A := by
      rw [← PowerSeries.subst_comp_subst_apply hu hA, inverse_subst u, PowerSeries.subst_X hA]
    _ = _ := by rw [coords_vector]

/-- The compositional inverse of a strict isomorphism is strict and intertwines the opposite
pair of laws. -/
public noncomputable def symm (u : StrictIso F G) : StrictIso G F where
  series := inverseSeries u
  constantCoeff_series := inverse_constantCoeff u
  comm := inverse_comm u
  coeff_one := inverse_coeff_one u

/-- Composing the forward strict coordinate after its inverse gives the variable. -/
public lemma subst_symm (u : StrictIso F G) : u.series.subst u.symm.series = PowerSeries.X :=
  subst_inverse u

/-- Composing the inverse strict coordinate after the forward coordinate gives the variable. -/
public lemma symm_subst (u : StrictIso F G) : u.symm.series.subst u.series = PowerSeries.X :=
  inverse_subst u

end StrictIso
end FormalGroup
