/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.DoubleCosetGroupMap
public import MathlibExt.RepresentationTheory.CoinducedGroupSquare

/-!
# **Actual coinduced support pulls back through the double-coset map**

For a commuting subgroup square, the original coinduction map sends
\(F\) to \(x\mapsto\psi(F(fx))\). Thus support in a target double-coset
class pulls back to the inverse image of that class under the actual
double-coset map. No injectivity, product preservation or inverse
comparison is needed for this map-level statement.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace Rep

universe u v
variable {k G G' : Type u} [CommRing k] [Group G] [Group G']
variable {H K : Subgroup G} {H' K' : Subgroup G'}

/-- **The given subgroup square sends actual subgroup elements into the target.**
If \(\iota_{H'}\alpha=f\iota_H\), then \(H\le f^{-1}H'\).

Source: derived here.
-/
theorem groupSquare_subgroup_le (f : G →* G') (α : H →* H')
    (hH : H'.subtype.comp α = f.comp H.subtype) : H ≤ H'.comap f := by
  intro x hx
  have he : (α ⟨x, hx⟩ : G') = f x :=
    congrArg (fun m : H →* G' => m ⟨x, hx⟩) hH
  rw [← he]
  exact (α ⟨x, hx⟩).property

/-- **The original coinduced support pulls back to its actual double-coset fiber.**
If \(F\) vanishes off \(\omega'\in H'\backslash G'/K'\), then
\(\operatorname{CoindSquare}(F)\) vanishes at every \(x\) whose actual
double-coset image is different from \(\omega'\).

Source: derived here.
-/
theorem coinducedGroupSquare_doubleCoset_support (f : G →* G')
    (α : H →* H') (β : K →* K')
    (hH : H'.subtype.comp α = f.comp H.subtype)
    (hK : K'.subtype.comp β = f.comp K.subtype)
    {B : Rep.{max u v} k H} {B' : Rep.{max u v} k H'} (ψ : res α B' ⟶ B)
    (F : coind H'.subtype B') (ω' : DoubleCoset.Quotient (H' : Set G') (K' : Set G'))
    (hF : ∀ y, DoubleCoset.mk H' K' y ≠ ω' → F.1 y = 0)
    (x : G) (hx : DoubleCoset.groupMap f (groupSquare_subgroup_le f α hH)
      (groupSquare_subgroup_le f β hK) (DoubleCoset.mk H K x) ≠ ω') :
    ((coinducedGroupSquare.{u, v} H.subtype H'.subtype α f hH.symm ψ).hom F).1 x = 0 := by
  rw [coinducedGroupSquare_apply]
  have hy : DoubleCoset.mk H' K' (f x) ≠ ω' := by simpa only [DoubleCoset.groupMap_mk] using hx
  rw [hF (f x) hy, map_zero]

end Rep
