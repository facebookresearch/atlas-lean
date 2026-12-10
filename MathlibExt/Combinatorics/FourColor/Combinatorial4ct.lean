/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/combinatorial4ct.v` in https://github.com/math-comp/fourcolor:
(c) Copyright 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Cube
public import MathlibExt.Combinatorics.FourColor.MinimalCounterexample

/-!
# The four colour theorem for hypermaps

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`combinatorial4ct.v`).

Every planar bridgeless hypermap is four-colourable, provided no hypermap is a minimal
counterexample. The proof passes to the plain cubic map `G.cube`, and shows by strong induction
on the number of darts that every planar, bridgeless, plain, precubic hypermap is
four-colourable: a smallest one that is not would be a minimal counterexample.

## Main statements

* `Hypermap.four_color_hypermap_of_no_minimalCounterExample`: if no hypermap is a minimal
  counterexample, every planar bridgeless hypermap is four-colourable. Gonthier's development
  discharges the hypothesis by `unavoidability the_reducibility`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

theorem precubic_of_cubic {G : Hypermap} (h : G.Cubic) : G.Precubic := fun x =>
  Function.IsPeriodicPt.minimalPeriod_le (by norm_num) (h x).1

/-- If no hypermap is a minimal counterexample, then every planar, bridgeless, plain, precubic
hypermap is four-colourable. -/
theorem fourColorable_of_no_minimalCounterExample
    (hU : ∀ G : Hypermap, ¬ G.MinimalCounterExample) :
    ∀ G : Hypermap, G.PlanarBridgelessPlainPrecubic → G.FourColorable := by
  suffices h : ∀ n, ∀ G : Hypermap, Fintype.card G.Dart = n →
      G.PlanarBridgelessPlainPrecubic → G.FourColorable from
    fun G hG => h _ G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn hG
    by_contra hcol
    exact hU G
      { toPlanarBridgelessPlainPrecubic := hG
        noncolorable := hcol
        minimal := fun G' hG' hlt => ih _ (hn ▸ hlt) G' rfl hG' }

/-- The four colour theorem for hypermaps (Gonthier's `four_color_hypermap`), from the
hypothesis that no hypermap is a minimal counterexample. -/
theorem four_color_hypermap_of_no_minimalCounterExample
    (hU : ∀ G : Hypermap, ¬ G.MinimalCounterExample) (G : Hypermap) (hp : G.Planar)
    (hb : G.Bridgeless) : G.FourColorable :=
  G.cube_colorable <| fourColorable_of_no_minimalCounterExample hU G.cube
    { planar := G.planar_cube.2 hp
      bridgeless := G.bridgeless_cube.2 hb
      plain := G.plain_cube
      precubic := precubic_of_cubic G.cubic_cube }

end Hypermap

end MetaMathlibExt.FourColor
