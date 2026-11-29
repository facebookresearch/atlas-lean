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

public import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerRetract
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Finite Tor data from split coefficient sequences

Finite Tor data give finite module length in every degree: terms beyond the chosen cutoff
are zero. For an actual split coefficient sequence, finite endpoint data construct middle
data at the maximum of their cutoffs. Native additive Tor followed by evaluation maps the
splitting, so the other coefficient need not be flat.

The Euler identity reuses the existing split-endpoint identity and independence of valid
finite data. The commutative ring and all module carriers retain the common universe of
FiniteTorData; endpoint cutoffs may differ and may be zero.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.FiniteTorData

variable (R : Type u) [CommRing R]

/-- For a commutative ring and module carriers in its universe, valid finite Tor data imply
finite module length in every degree, including the zero terms above the cutoff. -/
theorem length_ne_top_all {M N : ModuleCat.{u} R} (h : FiniteTorData R M N) (j : ℕ) :
    Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N) ≠ ⊤ := by
  by_cases hj : j < h.cutoff
  · exact h.length_ne_top j hj
  have hz := h.vanishes j (Nat.le_of_not_gt hj)
  have hl : Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N) = 0 :=
    Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)
  intro ht
  exact (by simp : (0 : ENat) ≠ ⊤) (hl.symm.trans ht)

/-- Over a commutative ring, actual splitting maps and finite endpoint Tor data construct
middle data at the maximum cutoff. All carriers have the original common universe, and
the other coefficient is arbitrary. No middle finiteness or vanishing premise is added. -/
def ofSplit {S : ShortComplex (ModuleCat.{u} R)} (s : S.Splitting)
    (N : ModuleCat.{u} R) (h₁ : FiniteTorData R S.X₁ N) (h₃ : FiniteTorData R S.X₃ N) :
    FiniteTorData R S.X₂ N where
  cutoff := max h₁.cutoff h₃.cutoff
  length_ne_top j _hj := by
    let F := Tor (ModuleCat.{u} R) j ⋙
      (evaluation (ModuleCat.{u} R) (ModuleCat.{u} R)).obj N
    let T := S.map F
    have hs : T.ShortExact := (s.map F).shortExact
    have hl : Module.length R T.X₂ = Module.length R T.X₁ + Module.length R T.X₃ :=
      Module.length_eq_add_of_exact T.f.hom T.g.hom
        ((ModuleCat.mono_iff_injective T.f).mp hs.mono_f)
        ((ModuleCat.epi_iff_surjective T.g).mp hs.epi_g)
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hs.exact)
    have hleft : Module.length R T.X₁ ≠ ⊤ := length_ne_top_all R h₁ j
    have hright : Module.length R T.X₃ ≠ ⊤ := length_ne_top_all R h₃ j
    change Module.length R T.X₂ ≠ ⊤
    rw [hl]
    intro ht
    exact (not_or.mpr ⟨hleft, hright⟩)
      ((ENat.add_eq_top (a := Module.length R T.X₁) (b := Module.length R T.X₃)).mp ht)
  vanishes j hj := by
    let F := Tor (ModuleCat.{u} R) j ⋙
      (evaluation (ModuleCat.{u} R) (ModuleCat.{u} R)).obj N
    let T := S.map F
    have hs : T.ShortExact := (s.map F).shortExact
    have hleft : IsZero T.X₁ :=
      h₁.vanishes j ((le_max_left h₁.cutoff h₃.cutoff).trans hj)
    have hright : IsZero T.X₃ :=
      h₃.vanishes j ((le_max_right h₁.cutoff h₃.cutoff).trans hj)
    exact hs.exact.isZero_X₂ (hleft.eq_of_src _ _) (hright.eq_of_tgt _ _)

/-- The finite Tor Euler characteristic of a split coefficient sequence is the sum of
the endpoint characteristics, even when their chosen valid cutoffs differ. The middle data
are constructed by ofSplit and the other coefficient need not be flat. -/
theorem euler_ofSplit {S : ShortComplex (ModuleCat.{u} R)} (s : S.Splitting)
    (N : ModuleCat.{u} R) (h₁ : FiniteTorData R S.X₁ N) (h₃ : FiniteTorData R S.X₃ N) :
    torEulerCharacteristic R (ofSplit R s N h₁ h₃) =
      torEulerCharacteristic R h₁ + torEulerCharacteristic R h₃ := by
  let h₂ := ofSplit R s N h₁ h₃
  have h := euler_splitEndpoints R s N h₂
  exact h.trans (congrArg₂ (fun a b : ℤ => a + b)
    (torEulerCharacteristic_eq_of_data R (splitEndpoints R s N h₂).1 h₁)
    (torEulerCharacteristic_eq_of_data R (splitEndpoints R s N h₂).2 h₃))

end CategoryTheory.FiniteTorData
