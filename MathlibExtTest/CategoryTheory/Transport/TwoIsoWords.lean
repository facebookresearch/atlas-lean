/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Transport.MappedIsoWords
public import MathlibExt.CategoryTheory.Transport.TwoIsoPastings

@[expose] public section

/-! # Existing two-Iso pastings used through the chronological word API -/

namespace MathlibExtTest.Transport.TwoIsoWords

open CategoryTheory

universe u v uD vD

variable {C : Type u} [Category.{v} C] {D : Type uD} [Category.{vD} D]
  {a b c p q r s : C}

example (F : C ⥤ D) (E : a ≅ b) (U : p ≅ q) (V : r ≅ s)
    (hE : IsTransportedIsoPasting E U V) :
    IsTransportedIsoWord (F.mapIso E)
      [isoWordRegionOf (F.mapIso U), isoWordRegionOf (F.mapIso V)] := by
  simpa only [List.map_cons, List.map_nil, isoWordRegionMap, isoWordRegionOf] using
    isTransportedIsoWord_mapIso F E ((isTransportedIsoPasting_iff_word E U V).mp hE)

example (E : a ≅ b) (U : p ≅ q) (V : r ≅ s) (W : b ≅ c)
    (hE : IsTransportedIsoPasting E U V) :
    IsTransportedIsoWord (E ≪≫ W)
      [isoWordRegionOf U, isoWordRegionOf V, isoWordRegionOf W] :=
  isTransportedIsoWord_trans E W ((isTransportedIsoPasting_iff_word E U V).mp hE)
    (isTransportedIsoWord_single W)

example (E E' : a ≅ b) (U : p ≅ q) (V : r ≅ s)
    (hE : IsTransportedIsoPasting E U V) (hE' : IsTransportedIsoPasting E' U V) : E = E' :=
  isTransportedIsoWord_unique ((isTransportedIsoPasting_iff_word E U V).mp hE)
    ((isTransportedIsoPasting_iff_word E' U V).mp hE')

#print axioms CategoryTheory.isTransportedIsoPasting_iff_word
#print axioms CategoryTheory.isTransportedIsoWord_mapIso

end MathlibExtTest.Transport.TwoIsoWords
