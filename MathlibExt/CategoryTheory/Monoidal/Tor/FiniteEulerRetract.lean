/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEuler
public import MathlibExt.CategoryTheory.Monoidal.TorLinearity
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public meta import Lean.Elab.Tactic.NormCast

/-!
# Finite Tor data under retracts and split coefficient sequences

Actual module retracts induce retracts of the native Tor objects in both variables. Thus
finite lengths and eventual vanishing descend to the retract at the same cutoff. For a split
short-exact coefficient sequence, finite Tor data on its middle coefficient construct data
for both endpoints, and the middle Euler characteristic is their sum.

The ring is arbitrary commutative and the module carriers retain its common universe, as in
the original finite-Tor interface. No Tor isomorphism, coefficient flatness or desired
vanishing result is supplied as a premise.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.FiniteTorData

variable (R : Type u) [CommRing R]
  {M N M' N' : ModuleCat.{u} R}

private def torRetract (rM : Retract M' M) (rN : Retract N' N) (j : ℕ) :
    Retract (((Tor (ModuleCat.{u} R) j).obj M').obj N')
      (((Tor (ModuleCat.{u} R) j).obj M).obj N) :=
  ((rM.map (Tor (ModuleCat.{u} R) j)).app N').trans
    (rN.map ((Tor (ModuleCat.{u} R) j).obj M))

/-- Actual module retracts in both variables transport finite Tor data downward. Each
induced Tor inclusion is a native split monomorphism, so lengths are finite and zero Tor
objects remain zero on the retract. The same arbitrary cutoff is retained. -/
def ofRetract (h : FiniteTorData R M N) (rM : Retract M' M) (rN : Retract N' N) :
    FiniteTorData R M' N' where
  cutoff := h.cutoff
  length_ne_top j hj := by
    let r := torRetract R rM rN j
    have hi : Function.Injective r.i := (ModuleCat.mono_iff_injective r.i).mp inferInstance
    exact Module.length_ne_top_iff.mpr
      ((Module.length_ne_top_iff.mp (h.length_ne_top j hj)).of_injective (f := r.i.hom) hi)
  vanishes j hj := by
    let r := torRetract R rM rN j
    have hi : Function.Injective r.i := (ModuleCat.mono_iff_injective r.i).mp inferInstance
    have : Subsingleton (((Tor (ModuleCat.{u} R) j).obj M).obj N) :=
      ModuleCat.isZero_iff_subsingleton.mp (h.vanishes j hj)
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun x y => hi (Subsingleton.elim (r.i x) (r.i y))⟩

/-- Finite Tor data for the middle coefficient of an actual split sequence construct
finite data for both endpoint coefficients. The native splitting maps define the two
module retracts; no endpoint Tor outcome is assumed. -/
def splitEndpoints {S : ShortComplex (ModuleCat.{u} R)} (s : S.Splitting)
    (N : ModuleCat.{u} R) (h : FiniteTorData R S.X₂ N) :
    FiniteTorData R S.X₁ N × FiniteTorData R S.X₃ N :=
  (ofRetract R h { i := S.f, r := s.r, retract := s.f_r } (Retract.refl N),
    ofRetract R h { i := s.s, r := S.g, retract := s.s_g } (Retract.refl N))

/-- The finite Tor Euler characteristic is additive along an actual split coefficient
sequence. Both endpoint data are derived from the middle through splitEndpoints, and the
coefficient on the other side need not be flat. The cutoff and common module world are
those of the given middle data. -/
theorem euler_splitEndpoints {S : ShortComplex (ModuleCat.{u} R)} (s : S.Splitting)
    (N : ModuleCat.{u} R) (h : FiniteTorData R S.X₂ N) :
    torEulerCharacteristic R h =
      torEulerCharacteristic R (splitEndpoints R s N h).1 +
        torEulerCharacteristic R (splitEndpoints R s N h).2 := by
  change (∑ j ∈ Finset.range h.cutoff, (-1 : ℤ) ^ j *
      (Module.length R (((Tor (ModuleCat.{u} R) j).obj S.X₂).obj N)).toNat) =
    (∑ j ∈ Finset.range h.cutoff, (-1 : ℤ) ^ j *
      (Module.length R (((Tor (ModuleCat.{u} R) j).obj S.X₁).obj N)).toNat) +
    (∑ j ∈ Finset.range h.cutoff, (-1 : ℤ) ^ j *
      (Module.length R (((Tor (ModuleCat.{u} R) j).obj S.X₃).obj N)).toNat)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  let F := (Tor (ModuleCat.{u} R) j).flip.obj N
  let : F.Additive := by
    constructor
    intro X Y f g
    change ((Tor (ModuleCat.{u} R) j).map (f + g)).app N =
      ((Tor (ModuleCat.{u} R) j).map f).app N + ((Tor (ModuleCat.{u} R) j).map g).app N
    exact congrArg (fun α => α.app N) ((Tor (ModuleCat.{u} R) j).map_add f g)
  let T := S.map F
  have hs : T.ShortExact := (s.map F).shortExact
  have hl : Module.length R T.X₂ = Module.length R T.X₁ + Module.length R T.X₃ :=
    Module.length_eq_add_of_exact T.f.hom T.g.hom
      ((ModuleCat.mono_iff_injective T.f).mp hs.mono_f)
      ((ModuleCat.epi_iff_surjective T.g).mp hs.epi_g)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hs.exact)
  have h₁ : Module.length R T.X₁ ≠ ⊤ :=
    (splitEndpoints R s N h).1.length_ne_top j (Finset.mem_range.mp hj)
  have h₃ : Module.length R T.X₃ ≠ ⊤ :=
    (splitEndpoints R s N h).2.length_ne_top j (Finset.mem_range.mp hj)
  have hnat := (congrArg ENat.toNat hl).trans (ENat.toNat_add h₁ h₃)
  have hi : ((Module.length R T.X₂).toNat : ℤ) =
      (Module.length R T.X₁).toNat + (Module.length R T.X₃).toNat := by exact_mod_cast hnat
  rw [hi, mul_add]

end CategoryTheory.FiniteTorData
