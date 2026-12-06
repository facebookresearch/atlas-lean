/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicCarryClasses

/-!
# Actual characteristic-two degree-two cyclic maps

The C2 carry class is nonzero on every nonzero F2 coefficient vector.
Inflation to C4 is a native coboundary, with the upper exponent bit as its
explicit 1-cochain. Restriction of the C4 carry is the actual C2 carry.
These are equalities of native group-cohomology maps and representatives;
no spectral-sequence or output nonvanishing premise is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace groupCohomology

abbrev cyclicTwo := Multiplicative (ZMod 2)
abbrev cyclicFour := Multiplicative (ZMod 4)

def cyclicFourQuotient : cyclicFour →* cyclicTwo where
  toFun g := Multiplicative.ofAdd ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) g.toAdd)
  map_one' := by change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) 0 = 0; exact map_zero _
  map_mul' g h := by
    change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (g.toAdd + h.toAdd) = _
    exact map_add _ _ _

def cyclicTwoSubgroup : cyclicTwo →* cyclicFour where
  toFun g := Multiplicative.ofAdd (2 * (g.toAdd.val : ZMod 4))
  map_one' := by decide
  map_mul' := by decide

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Nonzero coefficients give a nonzero native C2 carry class. -/
lemma cyclicCarryClass_two_nonzero (v : V) (hv : v ≠ 0) :
    cyclicCarryClass (k := ZMod 2) 2 v ≠ 0 := by
  intro hz
  have hb := (H2π_eq_zero_iff (cyclicCarryCocycle (k := ZMod 2) 2 v)).1 hz
  obtain ⟨f, hf⟩ := hb
  have h0 := congrFun hf (1, 1)
  change f 1 - f 1 + f 1 = (0 : V) at h0
  have hf0 : f 1 = 0 := by simpa only [sub_self, zero_add] using h0
  let g : cyclicTwo := Multiplicative.ofAdd (1 : ZMod 2)
  have h1 := congrFun hf (g, g)
  change f g - f (g * g) + f g = (1 : ℕ) • v at h1
  have hg : g * g = 1 := by decide
  rw [hg, hf0, sub_zero, one_nsmul] at h1
  have htwo : f g + f g = 0 := by
    calc
      f g + f g = (2 : ℕ) • f g := (two_nsmul _).symm
      _ = (2 : ZMod 2) • f g := (Nat.cast_smul_eq_nsmul (ZMod 2) 2 (f g)).symm
      _ = 0 := by rw [ZMod.natCast_self, zero_smul]
  rw [htwo] at h1
  exact hv h1.symm

/-- The actual upper exponent bit is a native inflation coboundary. -/
def cyclicFourUpperBit (v : V) : cyclicFour → V :=
  fun g => ((g.toAdd.val / 2 : ℕ) : ZMod 2) • v

lemma cyclicTwoCarry_inflation_coboundary (v : V) :
    (mapCocycles₂ cyclicFourQuotient
      (𝟙 (Rep.res cyclicFourQuotient (Rep.trivial (ZMod 2) cyclicTwo V)))
      (cyclicCarryCocycle (k := ZMod 2) 2 v)).val ∈
        coboundaries₂ (Rep.res cyclicFourQuotient (Rep.trivial (ZMod 2) cyclicTwo V)) := by
  refine ⟨cyclicFourUpperBit v, ?_⟩
  funext gh
  have h : ∀ g h : cyclicFour,
      ((h.toAdd.val / 2 : ℕ) : ZMod 2) - (((g * h).toAdd.val / 2 : ℕ) : ZMod 2) +
          ((g.toAdd.val / 2 : ℕ) : ZMod 2) =
        (((((cyclicFourQuotient g).toAdd.val + (cyclicFourQuotient h).toAdd.val) / 2 : ℕ)) :
          ZMod 2) := by decide
  change ((gh.2.toAdd.val / 2 : ℕ) : ZMod 2) • v -
      ((((gh.1 * gh.2).toAdd.val / 2 : ℕ) : ZMod 2) • v) +
        ((gh.1.toAdd.val / 2 : ℕ) : ZMod 2) • v = _
  rw [← sub_smul, ← add_smul, h gh.1 gh.2]
  exact Nat.cast_smul_eq_nsmul (ZMod 2) _ v

/-- The literal native inflation sends the nonzero C2 carry to zero in C4. -/
lemma cyclicCarryClass_two_inflation_zero (v : V) :
    map cyclicFourQuotient (𝟙 (Rep.res cyclicFourQuotient (Rep.trivial (ZMod 2) cyclicTwo V))) 2
        (cyclicCarryClass (k := ZMod 2) 2 v) = 0 := by
  have h := congrArg (fun f => f (cyclicCarryCocycle (k := ZMod 2) 2 v))
    (H2π_comp_map cyclicFourQuotient
      (𝟙 (Rep.res cyclicFourQuotient (Rep.trivial (ZMod 2) cyclicTwo V))))
  change map cyclicFourQuotient (𝟙 _) 2 (cyclicCarryClass (k := ZMod 2) 2 v) =
    H2π _ (mapCocycles₂ cyclicFourQuotient (𝟙 _) (cyclicCarryCocycle (k := ZMod 2) 2 v)) at h
  rw [h]
  exact (H2π_eq_zero_iff _).2 (cyclicTwoCarry_inflation_coboundary v)

/-- Restriction of the actual C4 carry cocycle is the actual C2 carry cocycle. -/
lemma cyclicCarryCocycle_four_restriction (v : V) :
    mapCocycles₂ cyclicTwoSubgroup
      (𝟙 (Rep.res cyclicTwoSubgroup (Rep.trivial (ZMod 2) cyclicFour V)))
        (cyclicCarryCocycle (k := ZMod 2) 4 v) = cyclicCarryCocycle (k := ZMod 2) 2 v := by
  apply Subtype.ext
  funext gh
  have h : ∀ g h : cyclicTwo,
      ((cyclicTwoSubgroup g).toAdd.val + (cyclicTwoSubgroup h).toAdd.val) / 4 =
        (g.toAdd.val + h.toAdd.val) / 2 := by decide
  change (((cyclicTwoSubgroup gh.1).toAdd.val + (cyclicTwoSubgroup gh.2).toAdd.val) / 4) • v = _
  rw [h gh.1 gh.2]

lemma cyclicCarryClass_four_restriction (v : V) :
    map cyclicTwoSubgroup (𝟙 (Rep.res cyclicTwoSubgroup (Rep.trivial (ZMod 2) cyclicFour V))) 2
        (cyclicCarryClass (k := ZMod 2) 4 v) = cyclicCarryClass (k := ZMod 2) 2 v := by
  have h := congrArg (fun f => f (cyclicCarryCocycle (k := ZMod 2) 4 v))
    (H2π_comp_map cyclicTwoSubgroup
      (𝟙 (Rep.res cyclicTwoSubgroup (Rep.trivial (ZMod 2) cyclicFour V))))
  change map cyclicTwoSubgroup (𝟙 _) 2 (cyclicCarryClass (k := ZMod 2) 4 v) =
    H2π _ (mapCocycles₂ cyclicTwoSubgroup (𝟙 _) (cyclicCarryCocycle (k := ZMod 2) 4 v)) at h
  rw [h, cyclicCarryCocycle_four_restriction]

lemma cyclicCarryClass_four_nonzero (v : V) (hv : v ≠ 0) :
    cyclicCarryClass (k := ZMod 2) 4 v ≠ 0 := by
  intro hz
  have h := cyclicCarryClass_four_restriction v
  rw [hz, map_zero] at h
  exact cyclicCarryClass_two_nonzero v hv h.symm

end groupCohomology
