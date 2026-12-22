/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HalfMenuFavoriteConfounding
import Mathlib.Tactic

open InformationTheory Finset

-- In a four-item menu with two favorites per person, even distinct saliences
-- two and five have identical pair shares at a common positive full-menu gap.
example {ι : Type*} [Fintype ι] (p r : ι → ℝ) (a b c d : ι → Bool)
    (pn : ∑ i,p i=1) (rn : ∑ i,r i=1) :
    let W := fun (q : ℝ) (v : Bool) => if v then q else 1
    let gap := fun (q : ℝ) (f : ι → ℝ) l j => (∑ i,f i*(W q (l i)-W q (j i)))/(4+2*(q-1))
    let pair := fun (q : ℝ) (f : ι → ℝ) l j => ∑ i,f i*(W q (l i)/(W q (l i)+W q (j i)))
    0<gap 2 p a b → gap 2 p a b=gap 5 r c d → pair 2 p a b=pair 5 r c d := by
  intro W gap pair pos eq
  exact ((half_menu_favorite_confounding 4 2 (by decide) 2 5 (by norm_num) (by norm_num)
    p r a b c d pn rn pos eq).1).mpr (Or.inr (by decide))
