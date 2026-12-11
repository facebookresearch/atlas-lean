/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/discharge.v` (math-comp/fourcolor):
Copyright (c) 2006-2015 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Part
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discharging

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`discharge.v`).

The 32 discharging rules of Robertson, Sanders, Seymour and Thomas are encoded as parts. A rule
`r` fitting exactly at a dart `y` moves one unit of charge from the face of `y` to the face of
`edge (face² y)`. The discharge score of a face of arity `n` is `10 * (6 - n)` plus the units it
receives minus the units it sends; in a planar plain cubic connected map the scores of the faces
sum to `120`, so some face has a positive score.

## Main definitions

* `drule1`, …, `drule32`: the rules; `baseDrules`: the 38 base parts (with multiplicities and
  specialisations); `theDrules`: their closure under reflection across the third spoke.
* `pickSourceDrules`, `pickTargetDrules`, `sortDrules`: the rule selections used to bound scores.
* `Hypermap.dscore`: the discharge score of a dart's face.

## Main statements

* `Hypermap.exists_dscore_pos`: some face of a planar plain cubic connected map has a positive
  score.
* `Hypermap.dscore_mirror`: the score of a face is unchanged in the mirror map.
* `Hypermap.dscore1_face_face_eq`, `Hypermap.dscore2_face_face_le`: the score sent across an
  edge is counted, and the net transfer bounded, by the source and target rules of the hub.
* `Hypermap.arity_lt_of_dscore1_le`: a face with a positive score has bounded arity.
* `Hypermap.dscore_le_dboundK_add`: the score of a hub is bounded by the transfer bounds of its
  edges.

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008).
* N. Robertson, D. P. Sanders, P. D. Seymour, R. Thomas, *The four-colour theorem*, J. Combin.
  Theory Ser. B 70 (1997), 2–44.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Prange

/-- Discharge rule `drule1`, Gonthier's
`Part $ * $ * $ 6+ $ * $ * $`. -/
def drule1 : Part :=
  .cons pr59 pr59 <| .cons pr59 pr59 <| .cons pr69 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .nil

/-- Discharge rule `drule2`, Gonthier's
`Part $ * $ 5 $ 7+ $ * $ * $`. -/
def drule2 : Part :=
  .cons pr59 pr59 <| .cons pr55 pr59 <| .cons pr79 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .nil

/-- Discharge rule `drule2'`, Gonthier's
`Part $ * $ 5 $ 7+ $ * $ * $ * $`. -/
def drule2' : Part :=
  .cons pr59 pr59 <| .cons pr55 pr59 <| .cons pr79 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .nil

/-- Discharge rule `drule3`, Gonthier's
`Part $ 5 $ 6- $ 6+ $ * $ * $`. -/
def drule3 : Part :=
  .cons pr55 pr59 <| .cons pr56 pr59 <| .cons pr69 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .nil

/-- Discharge rule `drule3'`, Gonthier's
`Part $ 5 $ 6- $ 6+ $ * $ * $ * $`. -/
def drule3' : Part :=
  .cons pr55 pr59 <| .cons pr56 pr59 <| .cons pr69 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .nil

/-- Discharge rule `drule4`, Gonthier's
`Part $ 6- $[5] 5 $ 6+ $ * $ * $ * $`. -/
def drule4 : Part :=
  .cons pr56 pr59 <| .cons pr55 pr55 <| .cons pr69 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .nil

/-- Discharge rule `drule4'`, Gonthier's
`Part $ 6- $[5] 6 $ 6+ $ * $ * $ * $`. -/
def drule4' : Part :=
  .cons pr56 pr59 <| .cons pr66 pr55 <| .cons pr69 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .nil

/-- Discharge rule `drule5`, Gonthier's
`Part $ 6 $[6- 5] 6 $ 6+ $ * $ * $ * $`. -/
def drule5 : Part :=
  .cons pr66 pr59 <| .cons6 pr56 pr55 <| .cons pr69 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .nil

/-- Discharge rule `drule6`, Gonthier's
`Part $ 6 $[6-] 5 $[5] 7+ $ * $ * $ * $`. -/
def drule6 : Part :=
  .cons pr66 pr59 <| .cons pr55 pr56 <| .cons pr79 pr55 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .nil

/-- Discharge rule `drule7`, Gonthier's
`Part $ 6 $[6 6-] 6 $[5] 7+ $ * $ * $ * $`. -/
def drule7 : Part :=
  .cons pr66 pr59 <| .cons6 pr66 pr56 <| .cons pr79 pr55 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .nil

/-- Discharge rule `drule8`, Gonthier's
`Part $ 5 $ 6- $ 7+ $ * $ * $ * $ * $`. -/
def drule8 : Part :=
  .cons pr55 pr59 <| .cons pr56 pr59 <| .cons pr79 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule9`, Gonthier's
`Part $ 6- $ 6- $ 7+ $ * $ * $ * $ 5 $`. -/
def drule9 : Part :=
  .cons pr56 pr59 <| .cons pr56 pr59 <| .cons pr79 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .cons pr55 pr59 <| .nil

/-- Discharge rule `drule10`, Gonthier's
`Part $ 5 $ 5 $ 7+ $ 5 $ 6+ $ * $ * $`. -/
def drule10 : Part :=
  .cons pr55 pr59 <| .cons pr55 pr59 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr69 pr59 <|
    .cons pr59 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule10'`, Gonthier's
`Part $ 5 $ 5 $ 7+ $ 5 $ 5 $ * $ * $`. -/
def drule10' : Part :=
  .cons pr55 pr59 <| .cons pr55 pr59 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr55 pr59 <|
    .cons pr59 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule11`, Gonthier's
`Part $ 6 $[5] 5 $ 7+ $ 5 $ 6+ $ * $ * $`. -/
def drule11 : Part :=
  .cons pr66 pr59 <| .cons pr55 pr55 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr69 pr59 <|
    .cons pr59 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule12`, Gonthier's
`Part $ 5 $[5] 5 $ 7+ $ 5 $[5] 5 $ * $ * $`. -/
def drule12 : Part :=
  .cons pr55 pr59 <| .cons pr55 pr55 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr55 pr55 <|
    .cons pr59 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule13`, Gonthier's
`Part $ 6 $[5] 5 $[5] 8+ $ 5 $ 5 $ * $ * $`. -/
def drule13 : Part :=
  .cons pr66 pr59 <| .cons pr55 pr55 <| .cons pr89 pr55 <| .cons pr55 pr59 <| .cons pr55 pr59 <|
    .cons pr59 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule14`, Gonthier's
`Part $ 5 $[5] 6 $ 7+ $ 5 $ * $ * $ * $`. -/
def drule14 : Part :=
  .cons pr55 pr59 <| .cons pr66 pr55 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule15`, Gonthier's
`Part $ 5 $ 6 $ 7+ $ 5 $ 7+ $ 5 $ 6 $`. -/
def drule15 : Part :=
  .cons pr55 pr59 <| .cons pr66 pr59 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr79 pr59 <|
    .cons pr55 pr59 <| .cons pr66 pr59 <| .nil

/-- Discharge rule `drule16`, Gonthier's
`Part $ 6 $ 6 $ 7+ $ 5 $ 5 $ 5 $ 6 $`. -/
def drule16 : Part :=
  .cons pr66 pr59 <| .cons pr66 pr59 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr55 pr59 <|
    .cons pr55 pr59 <| .cons pr66 pr59 <| .nil

/-- Discharge rule `drule17`, Gonthier's
`Part $ 5 $[6] 6 $ 7+ $ 5 $ 5 $ 7+ $ 5 $`. -/
def drule17 : Part :=
  .cons pr55 pr59 <| .cons pr66 pr66 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr55 pr59 <|
    .cons pr79 pr59 <| .cons pr55 pr59 <| .nil

/-- Discharge rule `drule18`, Gonthier's
`Part $ 6 $[5] 5 $[5] 7 $ 6+ $ * $ * $ 5 $`. -/
def drule18 : Part :=
  .cons pr66 pr59 <| .cons pr55 pr55 <| .cons pr77 pr55 <| .cons pr69 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .cons pr55 pr59 <| .nil

/-- Discharge rule `drule19`, Gonthier's
`Part $ 6 $ 6+ $ 8+ $[5] 5 $[5] 6 $ 5 $ 6 $`. -/
def drule19 : Part :=
  .cons pr66 pr59 <| .cons pr69 pr59 <| .cons pr89 pr59 <| .cons pr55 pr55 <| .cons pr66 pr55 <|
    .cons pr55 pr59 <| .cons pr66 pr59 <| .nil

/-- Discharge rule `drule20`, Gonthier's
`Part $ 5 $ 6 $ 7+ $ 6 $ 6 $ 5 $ 5 $`. -/
def drule20 : Part :=
  .cons pr55 pr59 <| .cons pr66 pr59 <| .cons pr79 pr59 <| .cons pr66 pr59 <| .cons pr66 pr59 <|
    .cons pr55 pr59 <| .cons pr55 pr59 <| .nil

/-- Discharge rule `drule21`, Gonthier's
`Part $ 6- $ 6 $[5] 7 $ 6+ $ * $ 5 $ 5 $`. -/
def drule21 : Part :=
  .cons pr56 pr59 <| .cons pr66 pr59 <| .cons pr77 pr55 <| .cons pr69 pr59 <| .cons pr59 pr59 <|
    .cons pr55 pr59 <| .cons pr55 pr59 <| .nil

/-- Discharge rule `drule22`, Gonthier's
`Part $ 5 $ 6 $[5] 7 $ 6+ $ * $ 5 $ 6 $`. -/
def drule22 : Part :=
  .cons pr55 pr59 <| .cons pr66 pr59 <| .cons pr77 pr55 <| .cons pr69 pr59 <| .cons pr59 pr59 <|
    .cons pr55 pr59 <| .cons pr66 pr59 <| .nil

/-- Discharge rule `drule23`, Gonthier's
`Part $ 5 $[5] 7 $ 7+ $ 5 $ * $ * $ * $`. -/
def drule23 : Part :=
  .cons pr55 pr59 <| .cons pr77 pr55 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule24`, Gonthier's
`Part $ 5 $ 5 $[5] 7 $ 7+ $ 6 $ 6 $ 5 $`. -/
def drule24 : Part :=
  .cons pr55 pr59 <| .cons pr55 pr59 <| .cons pr77 pr55 <| .cons pr79 pr59 <| .cons pr66 pr59 <|
    .cons pr66 pr59 <| .cons pr55 pr59 <| .nil

/-- Discharge rule `drule25`, Gonthier's
`Part $ 5 $ 5 $ 7+ $[* * 5] 7 $[6] 5 $ 5 $ * $`. -/
def drule25 : Part :=
  .cons pr55 pr59 <| .cons pr55 pr59 <| .cons pr79 pr59 <| .cons7 pr59 pr59 pr55 <|
    .cons pr55 pr66 <| .cons pr55 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule26`, Gonthier's
`Part $ 6 $ 6 $[5] 7 $ 7+ $ 5 $ 5 $ 6 $`. -/
def drule26 : Part :=
  .cons pr66 pr59 <| .cons pr66 pr59 <| .cons pr77 pr55 <| .cons pr79 pr59 <| .cons pr55 pr59 <|
    .cons pr55 pr59 <| .cons pr66 pr59 <| .nil

/-- Discharge rule `drule27`, Gonthier's
`Part $ 7+ $ 6 $[6 5 6+] 7 $ 7 $[5] 6- $ * $ * $`. -/
def drule27 : Part :=
  .cons pr79 pr59 <| .cons pr66 pr59 <| .cons7 pr66 pr55 pr69 <| .cons pr77 pr59 <|
    .cons pr56 pr55 <| .cons pr59 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule28`, Gonthier's
`Part $ 5 $ 5 $ 7+ $ 5 $ 5 $ * $ * $ 5 $`. -/
def drule28 : Part :=
  .cons pr55 pr59 <| .cons pr55 pr59 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr55 pr59 <|
    .cons pr59 pr59 <| .cons pr59 pr59 <| .cons pr55 pr59 <| .nil

/-- Discharge rule `drule29`, Gonthier's
`Part $ 5 $[5] 5 $ 7+ $ 5 $ * $ * $ 5 $ 5 $`. -/
def drule29 : Part :=
  .cons pr55 pr59 <| .cons pr55 pr55 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr59 pr59 <|
    .cons pr59 pr59 <| .cons pr55 pr59 <| .cons pr55 pr59 <| .nil

/-- Discharge rule `drule30`, Gonthier's
`Part $ 5 $ 5 $ 7+ $ 5 $[5] 6 $ 5 $ * $ * $`. -/
def drule30 : Part :=
  .cons pr55 pr59 <| .cons pr55 pr59 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr66 pr55 <|
    .cons pr55 pr59 <| .cons pr59 pr59 <| .cons pr59 pr59 <| .nil

/-- Discharge rule `drule31`, Gonthier's
`Part $ 5 $[5] 5 $ 7+ $ 5 $[6+] 5 $ 6+ $ * $ 6+ $`. -/
def drule31 : Part :=
  .cons pr55 pr59 <| .cons pr55 pr55 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr55 pr69 <|
    .cons pr69 pr59 <| .cons pr59 pr59 <| .cons pr69 pr59 <| .nil

/-- Discharge rule `drule31'`, Gonthier's
`Part $ 5 $[5] 5 $ 7+ $ 5 $[5] 5 $ 6+ $ * $ 6+ $`. -/
def drule31' : Part :=
  .cons pr55 pr59 <| .cons pr55 pr55 <| .cons pr79 pr59 <| .cons pr55 pr59 <| .cons pr55 pr55 <|
    .cons pr69 pr59 <| .cons pr59 pr59 <| .cons pr69 pr59 <| .nil

/-- Discharge rule `drule32`, Gonthier's
`Part $ 5 $ 6 $[5] 7 $ 7+ $ 6 $ 5 $ 5 $ 5 $`. -/
def drule32 : Part :=
  .cons pr55 pr59 <| .cons pr66 pr59 <| .cons pr77 pr55 <| .cons pr79 pr59 <| .cons pr66 pr59 <|
    .cons pr55 pr59 <| .cons pr55 pr59 <| .cons pr55 pr59 <| .nil


/-- **Base discharge rules** (Gonthier's `base_drules`): the 38 parts of the rules, with `drule1`
twice (it moves two units), `drule2` and `drule3` specialised by hub arity, `drule4` split by its
second spoke, and `drule10`, `drule31` specialised according to symmetry. -/
def baseDrules : List Part :=
  [drule1, drule1, drule2, drule2', drule3, drule3', drule4, drule4', drule5,
   drule6, drule7, drule8, drule9, drule10, drule10',
   drule11, drule12, drule13, drule14, drule15, drule16, drule17, drule18, drule19,
   drule20, drule21, drule22, drule23, drule24, drule25, drule26, drule27, drule28, drule29,
   drule30, drule31, drule31', drule32]

/-- **Rule symmetrization** (Gonthier's `symmetrize_drules`): each rule `p` is followed by its
reflection across the third spoke, `p' = rot (size p - 1)^[5] (mirror p)`, unless
`cmpPart p p' = subset`. -/
def symmetrizeDrules : List Part → List Part
  | [] => []
  | p :: r =>
    let p' := (Part.rot (p.size - 1))^[5] (Part.mirror p)
    let psr := p :: symmetrizeDrules r
    match cmpPart p p' with
    | .subset => psr
    | _ => p' :: psr

/-- **The discharge rules** (Gonthier's `the_drules`): `symmetrizeDrules baseDrules`. -/
def theDrules : List Part := symmetrizeDrules baseDrules

/-- **Source rules** (Gonthier's `pick_source_drules`): the rules of size `nhub`, which take units
from a hub of arity `nhub`. -/
def pickSourceDrules (nhub : ℕ) (r : List Part) : List Part :=
  r.filter (fun p => p.size == nhub)

/-- **Target rules** (Gonthier's `pick_target_drules`): the converse sectors `p'` of the rules
`p` whose converse hub range `u` (`Part.converse p = (u, p')`) contains `nhub`; these give units
to a hub of arity `nhub`. -/
def pickTargetDrules (nhub : ℕ) : List Part → List Part
  | [] => []
  | p :: r =>
    let c := Part.converse p
    let tr := pickTargetDrules nhub r
    if c.1.mem nhub then c.2 :: tr else tr

/-- **Sorted rules** (Gonthier's `sort_drules_result`): the number of rules forced by a part and
the list of rules that straddle it. -/
structure SortDrulesResult where
  /-- The number of rules whose part contains the sorting part. -/
  nbForced : ℕ
  /-- The rules neither forced nor excluded by the sorting part. -/
  straddling : List Part

/-- Accumulating loop of `sortDrules`: `n` counts the forced rules and `rs` accumulates the
straddling ones (in reverse order). -/
def sortDrulesRec (p : Part) : ℕ → List Part → List Part → SortDrulesResult
  | n, rs, [] => ⟨n, rs⟩
  | n, rs, p' :: r' =>
    match cmpPart p p' with
    | .subset => sortDrulesRec p (n + 1) rs r'
    | .straddle => sortDrulesRec p n (p' :: rs) r'
    | .disjoint => sortDrulesRec p n rs r'

/-- **Rule sorting** (Gonthier's `sort_drules`): the number of rules of `r` forced by `p`
(`cmpPart p r = subset`) and the rules of `r` that straddle `p`. -/
def sortDrules (p : Part) (r : List Part) : SortDrulesResult := sortDrulesRec p 0 [] r

/-- **Rule fork** (Gonthier's `drule_fork`): the source and target rules for hub size `nhub`,
`(pickSourceDrules nhub theDrules, pickTargetDrules nhub theDrules)`. -/
def druleFork (nhub : ℕ) : List Part × List Part :=
  (pickSourceDrules nhub theDrules, pickTargetDrules nhub theDrules)

/-- **Score base** (Gonthier's `dboundK`): `10 * (6 - nhub)` as an integer, for `nhub ≥ 5`:
`10` for `nhub ≤ 5`, and `-((nhub - 6) * 10)` otherwise. -/
def dboundK (nhub : ℕ) : ℤ :=
  match nhub - 5 with
  | n + 1 => - ((n * 10 : ℕ) : ℤ)
  | 0 => 10

namespace Hypermap

variable (G : Hypermap)

open Classical in
/-- **Score transfer across an edge** (Gonthier's `dscore1`): the number of rules of `theDrules`
that fit exactly at `invFace2 x`; each moves one unit from the face of `x` to that of `edge x`. -/
noncomputable def dscore1 (x : G.Dart) : ℤ :=
  (theDrules.countP fun r => decide (G.ExactFitp (G.invFace2 x) r) : ℕ)

/-- **Net transfer across an edge** (Gonthier's `dscore2`): `dscore1 (edge x) - dscore1 x`. -/
noncomputable def dscore2 (x : G.Dart) : ℤ := G.dscore1 (G.edge x) - G.dscore1 x

open Classical in
/-- **Discharge score** (Gonthier's `dscore`): `60 - 10 * arity x` plus the net transfers
`dscore2 y` over the darts `y` of the face of `x`. -/
noncomputable def dscore (x : G.Dart) : ℤ :=
  60 - 10 * (G.arity x : ℤ) + ∑ y ∈ Finset.univ.filter (G.cface x), G.dscore2 y

open Classical in
/-- **Rule count bound** (Gonthier's `dbound1`): the number of part sectors of `r` that `x`
fits. -/
noncomputable def dbound1 (r : List Part) (x : G.Dart) : ℕ :=
  r.countP fun p => decide (G.fitp x p)

/-- **Net rule bound** (Gonthier's `dbound2`): `dbound1 r x - dbound1 r' x` as an integer. -/
noncomputable def dbound2 (r r' : List Part) (x : G.Dart) : ℤ :=
  (G.dbound1 r x : ℤ) - (G.dbound1 r' x : ℤ)

variable {G}

lemma dscore_of_cface {x y : G.Dart} (h : G.cface x y) : G.dscore x = G.dscore y := by
  classical
  unfold dscore
  rw [G.arity_of_cface h]
  congr 2
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hz => G.cface_trans (G.cface_symm h) hz, fun hz => G.cface_trans h hz⟩

open Classical in
/-- Sums over a face orbit are sums over the iterates `face^i x`, `i < arity x`. -/
lemma sum_cface_eq_sum_range {M : Type*} [AddCommMonoid M] (x : G.Dart) (g : G.Dart → M) :
    ∑ y ∈ Finset.univ.filter (G.cface x), g y =
      ∑ i ∈ Finset.range (G.arity x), g (G.face^[i] x) := by
  have himg : (Finset.range (G.arity x)).image (fun i => G.face^[i] x) =
      Finset.univ.filter (G.cface x) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact G.cface_face_iterate x i
    · intro h
      obtain ⟨n, rfl⟩ := cface_iff_exists_iterate.1 h
      exact ⟨n % G.arity x, Nat.mod_lt _ (G.arity_pos x), Function.iterate_mod_minimalPeriod_eq⟩
  rw [← himg, Finset.sum_image]
  intro i hi j hj hij
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa [arity] using hi)
    (by simpa [arity] using hj) hij

open Classical in
lemma card_filter_cface (x : G.Dart) : (Finset.univ.filter (G.cface x)).card = G.arity x := by
  have := sum_cface_eq_sum_range x (fun _ => (1 : ℕ))
  simpa using this

open Classical in
/-- The number of face orbits is `Σ_x 1 / arity x`. -/
lemma numOrbits_face_eq_sum :
    (numOrbits G.facePerm : ℚ) = ∑ x : G.Dart, (1 : ℚ) / G.arity x := by
  let q : G.Dart → Quotient (Equiv.Perm.SameCycle.setoid G.facePerm) := Quotient.mk _
  rw [← Finset.sum_fiberwise Finset.univ q]
  have hfib : ∀ c, ∑ x ∈ Finset.univ.filter (fun x => q x = c), (1 : ℚ) / G.arity x = 1 := by
    intro c
    induction c using Quotient.inductionOn with
    | h y =>
      have hset : Finset.univ.filter (fun x => q x = q y) = Finset.univ.filter (G.cface y) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q, Quotient.eq]
        exact ⟨fun h => G.cface_symm h, fun h => G.cface_symm h⟩
      rw [hset, Finset.sum_congr rfl (fun x hx => show (1 : ℚ) / G.arity x = 1 / G.arity y by
        rw [G.arity_of_cface (Finset.mem_filter.1 hx).2]), Finset.sum_const,
        card_filter_cface, nsmul_eq_mul]
      have : (G.arity y : ℚ) ≠ 0 := by exact_mod_cast (G.arity_pos y).ne'
      exact mul_one_div_cancel this
  rw [Finset.sum_congr rfl (fun c _ => hfib c), Finset.sum_const, Finset.card_univ, numOrbits,
    Nat.card_eq_fintype_card]
  simp

open Classical in
/-- Gonthier's `dscore_roots`, as a weighted sum: `Σ_x dscore x / arity x = 60 F - 10 D`, where
`F` is the number of faces and `D` the number of darts. -/
lemma sum_dscore_div_arity :
    ∑ x : G.Dart, (G.dscore x : ℚ) / G.arity x =
      60 * numOrbits G.facePerm - 10 * Fintype.card G.Dart := by
  have hpos : ∀ x, (0 : ℚ) < G.arity x := fun x => by exact_mod_cast G.arity_pos x
  have h1 : ∀ x, (G.dscore x : ℚ) / G.arity x = 60 / G.arity x - 10 +
      ∑ y : G.Dart, if G.cface x y then (G.dscore2 y : ℚ) / G.arity y else 0 := by
    intro x
    have hx := (hpos x).ne'
    simp only [dscore, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_sum, add_div, sub_div]
    rw [Finset.sum_div, ← Finset.sum_filter]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [G.arity_of_cface (Finset.mem_filter.1 hy).2]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_comm]
  have h2 : ∀ y : G.Dart, ∑ x : G.Dart, (if G.cface x y then (G.dscore2 y : ℚ) / G.arity y else 0)
      = G.dscore2 y := by
    intro y
    rw [← Finset.sum_filter, Finset.sum_const]
    have : (Finset.univ.filter fun x => G.cface x y) = Finset.univ.filter (G.cface y) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => G.cface_symm h, fun h => G.cface_symm h⟩
    rw [this, card_filter_cface, nsmul_eq_mul]
    have := (hpos y).ne'
    field_simp
  rw [Finset.sum_congr rfl (fun y _ => h2 y)]
  have h3 : ∑ y : G.Dart, (G.dscore2 y : ℚ) = 0 := by
    simp only [dscore2, Int.cast_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Fintype.sum_bijective G.edge G.edge_bijective _ _ (fun _ => rfl)
  rw [h3, numOrbits_face_eq_sum, Finset.mul_sum, Finset.sum_const, Finset.card_univ]
  simp only [nsmul_eq_mul, add_zero, mul_one_div]
  ring

/-- **A positive score** (Gonthier's `posz_dscore`): in a planar plain cubic connected map some
face has a positive discharge score. -/
theorem exists_dscore_pos (hG : G.PlanarPlainCubicConnected) : ∃ x, 0 < G.dscore x := by
  by_contra hneg
  simp only [not_exists, not_lt] at hneg
  have hE := (cubic_Euler hG.toPlainCubicConnected).1 hG.planar
  have hS := sum_dscore_div_arity (G := G)
  have hle : ∑ x : G.Dart, (G.dscore x : ℚ) / G.arity x ≤ 0 := by
    apply Finset.sum_nonpos
    intro x _
    apply div_nonpos_of_nonpos_of_nonneg
    · exact_mod_cast hneg x
    · positivity
  have hE' : (6 * numOrbits G.facePerm : ℚ) = Fintype.card G.Dart + 12 := by exact_mod_cast hE
  linarith

lemma invFace2_face_face' (x : G.Dart) : G.face (G.face (G.invFace2 x)) = x := by
  simp only [invFace2, face_edge_node]

lemma arity_invFace2 (x : G.Dart) : G.arity (G.invFace2 x) = G.arity x := by
  conv_rhs => rw [← invFace2_face_face' x]
  rw [G.arity_face, G.arity_face]

lemma invFace2_face_face (x : G.Dart) : G.invFace2 (G.face (G.face x)) = x := by
  simp only [invFace2, edge_node_face]

/-- Gonthier's `sort_dbound1_eq`: if `x` fits `p`, the rules of `ru` that `x` fits are the rules
forced by `p` plus the straddling rules that `x` fits. -/
lemma dbound1_sortDrules {p : Part} {x : G.Dart} (hp : G.fitp x p) (ru : List Part) :
    G.dbound1 ru x = (sortDrules p ru).nbForced + G.dbound1 (sortDrules p ru).straddling x := by
  classical
  suffices h : ∀ n rs, G.dbound1 ru x + n + G.dbound1 rs x =
      (sortDrulesRec p n rs ru).nbForced + G.dbound1 (sortDrulesRec p n rs ru).straddling x by
    simpa [sortDrules, dbound1] using h 0 []
  induction ru with
  | nil => intro n rs; simp [sortDrulesRec, dbound1]
  | cons r ru ih =>
    intro n rs
    have hc := G.fitp_cmp hp r
    unfold sortDrulesRec
    cases hcmp : cmpPart p r with
    | subset =>
      simp only [hcmp, RelHolds] at hc ⊢
      rw [← ih]; simp [dbound1, hc]; omega
    | straddle =>
      simp only [] ; rw [← ih]; simp [dbound1, List.countP_cons]; omega
    | disjoint =>
      simp only [hcmp, RelHolds] at hc ⊢
      rw [← ih]; simp [dbound1, hc]

/-- Gonthier's `dbound1_eq`: the score sent across `face (face x)` is the number of source rules
fitting `x`, for a hub of arity `nhub`. -/
lemma dscore1_face_face_eq {nhub : ℕ} {x : G.Dart} (hx : G.arity x = nhub) :
    G.dscore1 (G.face (G.face x)) = G.dbound1 (pickSourceDrules nhub theDrules) x := by
  classical
  simp only [dscore1, dbound1, invFace2_face_face, pickSourceDrules, List.countP_filter, ExactFitp]
  congr 1
  apply List.countP_congr
  intro r _
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, hx]
  tauto

/-- Gonthier's `dboundK_eq`: in a pentagonal map, for a hub `x` of arity `nhub`,
`dboundK nhub = 60 - 10 * arity x`. -/
lemma dboundK_eq {nhub : ℕ} {x : G.Dart} (hG : G.Pentagonal) (hx : G.arity x = nhub) :
    dboundK nhub = 60 - 10 * (G.arity x : ℤ) := by
  have h5 := hG x
  rw [hx] at h5 ⊢
  unfold dboundK
  obtain ⟨n, rfl⟩ : ∃ n, nhub = n + 5 := ⟨nhub - 5, by omega⟩
  rcases n with _ | n
  · simp
  · simp only [show n + 1 + 5 - 5 = n + 1 by omega]
    push_cast
    ring

/-- Gonthier's `dscore_cap1`: if every edge transfers at most `m` units, a dart with a positive
score has arity below every `d` with `59 < (10 - m) * d`. -/
lemma arity_lt_of_dscore1_le {m : ℕ} (hm : ∀ y : G.Dart, G.dscore1 y ≤ m) {x : G.Dart}
    (hx : 0 < G.dscore x) {d : ℕ} (hd : 59 < (10 - m) * d) : G.arity x < d := by
  classical
  by_contra had
  push Not at had
  have hm10 : m < 10 := by
    by_contra h
    rw [show 10 - m = 0 by omega] at hd
    simp at hd
  have h1 : G.dscore x ≤ 60 - 10 * (G.arity x : ℤ) + G.arity x * m := by
    unfold dscore
    rw [sum_cface_eq_sum_range]
    have : ∑ i ∈ Finset.range (G.arity x), G.dscore2 (G.face^[i] x) ≤
        ∑ i ∈ Finset.range (G.arity x), (m : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      have h0 : (0 : ℤ) ≤ G.dscore1 (G.face^[i] x) := by unfold dscore1; positivity
      have := hm (G.edge (G.face^[i] x))
      unfold dscore2
      linarith
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have h2 : ((10 - m : ℕ) : ℤ) * d ≤ ((10 - m : ℕ) : ℤ) * G.arity x := by
    apply mul_le_mul_of_nonneg_left (by exact_mod_cast had) (by positivity)
  have h3 : (59 : ℤ) < ((10 - m : ℕ) : ℤ) * d := by exact_mod_cast hd
  push_cast [Nat.cast_sub hm10.le] at h2 h3
  nlinarith

lemma size_le_eight_of_mem_theDrules : ∀ r ∈ theDrules, Prange.pr58.mem r.size = true := by
  decide +kernel

/-- Gonthier's `source_drules_range`: there are no source rules for a hub arity outside
`[5, 8]`. -/
lemma pickSourceDrules_eq_nil {nhub : ℕ} (h : Prange.pr58.mem nhub = false) :
    pickSourceDrules nhub theDrules = [] := by
  rw [pickSourceDrules, List.filter_eq_nil_iff]
  intro r hr
  have := size_le_eight_of_mem_theDrules r hr
  simp only [beq_iff_eq]
  rintro rfl
  rw [this] at h
  exact Bool.noConfusion h

open Classical in
private lemma countP_exactFitp_le_countP_target {nhub : ℕ} {x y : G.Dart}
    (hconv : ∀ r : Part, G.ExactFitp y r →
      (Part.converse r).1.mem nhub = true ∧ G.fitp x (Part.converse r).2) :
    ∀ l : List Part, (l.countP fun r => decide (G.ExactFitp y r)) ≤
      (pickTargetDrules nhub l).countP fun r => decide (G.fitp x r) := by
  intro l
  induction l with
  | nil => simp [pickTargetDrules]
  | cons r l ih =>
    simp only [pickTargetDrules]
    by_cases hr : G.ExactFitp y r
    · obtain ⟨hu, hf⟩ := hconv r hr
      simp only [List.countP_cons, hr, decide_true, ↓reduceIte, hu, hf]
      omega
    · simp only [List.countP_cons, hr, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      by_cases hu : (Part.converse r).1.mem nhub = true
      · simp only [hu, ↓reduceIte, List.countP_cons]
        split <;> omega
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- **Single-edge bound** (Gonthier's `dbound2_leq`): in a plain cubic pentagonal map, the net
transfer across `face (face x)` for a hub of arity `nhub` is at most
`dbound2 (pickTargetDrules nhub theDrules) (pickSourceDrules nhub theDrules) x`. -/
theorem dscore2_face_face_le (hG : G.PlainCubicPentagonal) {nhub : ℕ} {x : G.Dart}
    (hx : G.arity x = nhub) :
    G.dscore2 (G.face (G.face x)) ≤
      G.dbound2 (pickTargetDrules nhub theDrules) (pickSourceDrules nhub theDrules) x := by
  classical
  unfold dscore2 dbound2
  rw [dscore1_face_face_eq hx]
  have hconv : ∀ r : Part, G.ExactFitp (G.invFace2 (G.edge (G.face (G.face x)))) r →
      (Part.converse r).1.mem nhub = true ∧ G.fitp x (Part.converse r).2 := by
    intro r hr
    have := tightFitp_converse hG hr
    rw [invFace2_face_face', hG.plain.edge_edge, invFace2_face_face] at this
    exact ⟨hx ▸ this.1, this.2⟩
  have := countP_exactFitp_le_countP_target hconv theDrules
  unfold dscore1 dbound1
  linarith [show ((theDrules.countP fun r =>
      decide (G.ExactFitp (G.invFace2 (G.edge (G.face (G.face x)))) r) : ℕ) : ℤ) ≤
    ((pickTargetDrules nhub theDrules).countP fun r => decide (G.fitp x r) : ℕ) by
      exact_mod_cast this]

/-- In a pentagonal map, the score of a hub `x` with `arity x = nhub` is bounded by
`dboundK nhub` plus the transfer bounds over the darts `face^k (invFace2 x)`, given the
single-edge bound `dscore2 (face (face y)) ≤ dbound2 rt rs y` for darts of arity `nhub`
(Gonthier's `dbound2_leq`); this is the bound of Gonthier's `dscore_cap2`. -/
lemma dscore_le_dboundK_add {nhub : ℕ} {rt rs : List Part} (hG : G.Pentagonal)
    (hle : ∀ y : G.Dart, G.arity y = nhub → G.dscore2 (G.face (G.face y)) ≤ G.dbound2 rt rs y)
    {x : G.Dart} (hx : G.arity x = nhub) :
    G.dscore x ≤ dboundK nhub +
      ∑ k ∈ Finset.range nhub, G.dbound2 rt rs (G.face^[k] (G.invFace2 x)) := by
  classical
  have hx1 : G.arity (G.invFace2 x) = nhub := by rw [arity_invFace2, hx]
  unfold dscore
  rw [dboundK_eq hG hx]
  have hsum : ∑ y ∈ Finset.univ.filter (G.cface x), G.dscore2 y =
      ∑ k ∈ Finset.range nhub, G.dscore2 (G.face (G.face (G.face^[k] (G.invFace2 x)))) := by
    rw [sum_cface_eq_sum_range, hx]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    conv_lhs => rw [← invFace2_face_face' x]
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [hsum]
  have : ∑ k ∈ Finset.range nhub, G.dscore2 (G.face (G.face (G.face^[k] (G.invFace2 x)))) ≤
      ∑ k ∈ Finset.range nhub, G.dbound2 rt rs (G.face^[k] (G.invFace2 x)) :=
    Finset.sum_le_sum (fun k _ => hle _ (by rw [G.arity_face_iterate]; exact hx1))
  linarith

/-! ### Mirror symmetry of the score -/

private lemma mirror_face_face (w : G.Dart) : G.mirror.face (G.face w) = w :=
  G.facePerm.symm_apply_apply w

private lemma face_mirror_face (w : G.Dart) : G.face (G.mirror.face w) = w :=
  G.facePerm.apply_symm_apply w

private lemma mirror_face_mirror_face (z : G.Dart) :
    G.mirror.face (G.mirror.face z) = G.invFace2 z := by
  change G.facePerm.symm (G.facePerm.symm z) = _
  simp only [facePerm_symm_apply, invFace2]

private lemma mirror_facePerm_symm_apply (w : G.Dart) : G.mirror.facePerm.symm w = G.face w := by
  rw [Equiv.symm_apply_eq]
  exact (mirror_face_face w).symm

private lemma mirror_invFace2_face (z : G.Dart) :
    G.mirror.invFace2 (G.face z) = G.face (G.face (G.face z)) := by
  unfold invFace2
  rw [← G.mirror.facePerm_symm_apply, ← G.mirror.facePerm_symm_apply,
    mirror_facePerm_symm_apply, mirror_facePerm_symm_apply]

private lemma size_rot_iterate (n k : ℕ) (p : Part) : ((Part.rot n)^[k] p).size = p.size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Part.size_rot, ih]

private lemma exactFitp_rot_pred (H : Hypermap) (q : Part) (y : H.Dart) :
    H.ExactFitp y (Part.rot (q.size - 1) q) ↔ H.ExactFitp (H.face y) q := by
  by_cases hy : H.arity y = q.size
  · rw [exactFitp_rot (Nat.sub_le q.size 1) (H.face y), ← Function.iterate_succ_apply,
      show (q.size - 1).succ = H.arity y by have := H.arity_pos y; omega, H.face_iterate_arity]
  · constructor
    · intro h
      exact absurd (by rw [← Part.size_rot (q.size - 1) q]; exact h.1) hy
    · intro h
      exact absurd (by rw [← H.arity_face]; exact h.1) hy

/-- Rotating a part `k` times by `size - 1` subparts moves its exact fits `k` darts backwards:
`ExactFitp y (rot (size q - 1)^[k] q) ↔ ExactFitp (face^k y) q`. -/
private lemma exactFitp_rot_pred_iterate (H : Hypermap) (q : Part) (k : ℕ) (y : H.Dart) :
    H.ExactFitp y ((Part.rot (q.size - 1))^[k] q) ↔ H.ExactFitp (H.face^[k] y) q := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    have h := exactFitp_rot_pred H ((Part.rot (q.size - 1))^[k] q) y
    rw [size_rot_iterate] at h
    rw [Function.iterate_succ_apply', h, ih, ← Function.iterate_succ_apply]

open Classical in
/-- In a plain cubic map, for darts `a` and `b = face⁻⁵ a`, the rules of a symmetrized list that
fit `a` exactly in the mirror map are as many as those that fit `b` exactly in the map: each rule
`p` and its reflection `p'` swap places. -/
private lemma countP_symmetrizeDrules_mirror (hG : G.PlainCubic) {a b : G.Dart}
    (hab : G.mirror.face^[5] a = b) (hba : G.face^[5] b = a) (l : List Part) :
    (symmetrizeDrules l).countP (fun r => decide (G.mirror.ExactFitp a r)) =
      (symmetrizeDrules l).countP (fun r => decide (G.ExactFitp b r)) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have hA : G.mirror.ExactFitp a ((Part.rot (q.size - 1))^[5] (Part.mirror q)) ↔
        G.ExactFitp b q := by
      have h := exactFitp_rot_pred_iterate G.mirror (Part.mirror q) 5 a
      rw [Part.size_mirror, hab] at h
      rw [h, ← exactFitp_mirror hG, Part.mirror_mirror]
    have hB : G.ExactFitp b ((Part.rot (q.size - 1))^[5] (Part.mirror q)) ↔
        G.mirror.ExactFitp a q := by
      have h := exactFitp_rot_pred_iterate G (Part.mirror q) 5 b
      rw [Part.size_mirror, hba] at h
      rw [h, exactFitp_mirror hG]
    have hsz : ((Part.rot (q.size - 1))^[5] (Part.mirror q)).size = q.size := by
      rw [size_rot_iterate, Part.size_mirror]
    simp only [symmetrizeDrules]
    split
    · next hc =>
      have hC : G.mirror.ExactFitp a q ↔ G.ExactFitp b q := by
        constructor
        · intro h
          have h' := fitp_cmp h.2 ((Part.rot (q.size - 1))^[5] (Part.mirror q))
          rw [hc] at h'
          exact hA.1 ⟨by rw [hsz]; exact h.1, h'⟩
        · intro h
          have h' := fitp_cmp h.2 ((Part.rot (q.size - 1))^[5] (Part.mirror q))
          rw [hc] at h'
          exact hB.1 ⟨by rw [hsz]; exact h.1, h'⟩
      simp only [List.countP_cons, ih, hC]
    · simp only [List.countP_cons, ih, hA, hB]
      split_ifs <;> omega

/-- The transfer across an edge is unchanged by reflection: `dscore1 (mirror G) (face z) =
dscore1 G z` (the key step of Gonthier's `dscore_mirror`). -/
private lemma mirror_dscore1_face (hG : G.PlainCubic) (z : G.Dart) :
    G.mirror.dscore1 (G.face z) = G.dscore1 z := by
  unfold dscore1
  rw [mirror_invFace2_face]
  congr 1
  refine countP_symmetrizeDrules_mirror hG ?_ ?_ baseDrules
  · change G.mirror.face (G.mirror.face (G.mirror.face (G.mirror.face (G.mirror.face
      (G.face (G.face (G.face z))))))) = G.invFace2 z
    rw [mirror_face_face, mirror_face_face, mirror_face_face, mirror_face_mirror_face]
  · change G.face (G.face (G.face (G.face (G.face (G.invFace2 z))))) = G.face (G.face (G.face z))
    rw [invFace2_face_face']

/-- **Mirror invariance of the score** (Gonthier's `dscore_mirror`): in a plain cubic map, the
discharge score of a face is the same in the mirror map. -/
theorem dscore_mirror {G : Hypermap} (hG : G.PlainCubic) (x : G.Dart) :
    G.mirror.dscore x = G.dscore x := by
  classical
  unfold dscore
  rw [G.arity_mirror]
  congr 1
  have hS : Finset.univ.filter (G.mirror.cface x) = Finset.univ.filter (G.cface x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mirror_cface]
  have h2 : ∀ y, G.mirror.dscore2 y = G.dscore2 (G.mirror.face y) := by
    intro y
    have e1 : G.mirror.edge y = G.face (G.edge (G.mirror.face y)) := by
      change G.face (G.node y) = G.face (G.edge (G.facePerm.symm y))
      rw [facePerm_symm_apply, hG.plain.edge_edge]
    have e2 := mirror_dscore1_face hG (G.mirror.face y)
    rw [face_mirror_face] at e2
    unfold dscore2
    rw [e1, mirror_dscore1_face hG, e2]
  rw [hS, Finset.sum_congr rfl (fun y _ => h2 y)]
  refine Finset.sum_equiv G.facePerm.symm (fun y => ?_) (fun y _ => rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← G.cface_face_right (y := G.facePerm.symm y)]
  exact iff_of_eq (congrArg (G.cface x) (G.facePerm.apply_symm_apply y)).symm

end Hypermap

end MetaMathlibExt.FourColor
