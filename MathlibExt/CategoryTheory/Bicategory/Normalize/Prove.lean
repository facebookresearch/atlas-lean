/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Normalize.Audit

public meta section


/-!
# Normalize.Prove — staged driver `bicat_normalize`

`bicat_normalize` tries bicategory coherence, pseudofunctor coherence, and
interchange. If these do not close the goal, it tries canonicalizing constraint
blocks and merging whiskered factors before `bicat_decide`. Later stages use
`push_map2` to distribute `F.map₂` over `≫` and whiskering.
-/

namespace CategoryTheory.Normalize

open Lean Meta Elab Tactic
open CategoryTheory Bicategory
open Mathlib.Tactic.FunctorCoherence

/-- The three plain deciders, in increasing cost.

`done` after each alternative is load-bearing. Mathlib's `bicategory` is a
normalising tactic: when it cannot close the goal it leaves the
`bicategory_nf` residue behind and reports success, so a bare
`first | bicategory | …` commits to it and never reaches later alternatives.
-/
syntax "bicat_decide" : tactic

macro_rules
  | `(tactic| bicat_decide) =>
    `(tactic| first
        | (bicategory; done)
        | (functor_coherence; done)
        | (interchange'; done))

/-! ### The fourth layer: distributing `map₂`

`interchange` states its own boundary: "`map₂` is never pushed through `≫`".
`push_map2` closes it, and it is pure `simp only` because prelax
functoriality is confluent: `map₂_comp`, `map₂_id` and whisker laws push
`map₂` towards leaves, and `map₂_associator` / `map₂_left_unitor` /
`map₂_right_unitor` convert `map₂` of a constraint into `mapComp` / `mapId`.

It also unfolds `⊗≫`, safe here only because the
`BicategoricalCoherence.*_iso` instance lemmas are in the same set.
-/

/-- `push_map2 [lemmas]` distributes `F.map₂` over `≫`, `◁`, `▷`,
`map₂_comp`, `map₂_whisker`, and converts `map₂` of associator/unitors to
`mapComp`/`mapId`. Unfolds `bicategoricalComp`/`IsoComp` to expose coherence.
The optional simp lemmas are spliced into the set. -/
syntax "push_map2" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

/-- Distribute `map₂` over vertical composition while keeping mapped
whiskered 2-cells atomic. Useful normal form when ordinary `push_map2`
would expose `mapComp` sandwiches hiding an interchange. -/
syntax "push_map2_vertical" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| push_map2_vertical) => `(tactic| push_map2_vertical [])
  | `(tactic| push_map2_vertical $loc:location) =>
    `(tactic| push_map2_vertical [] $loc)
  | `(tactic| push_map2_vertical [$ls,*]) =>
    `(tactic| set_option linter.unusedSimpArgs false in
        simp only [bicategoricalComp, bicategoricalIsoComp,
          BicategoricalCoherence.refl_iso,
          BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso,
          BicategoricalCoherence.assoc_iso,
          BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
          BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
          BicategoricalCoherence.right'_iso,
          PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_id,
          Pseudofunctor.map₂_associator, Pseudofunctor.map₂_left_unitor,
          Pseudofunctor.map₂_right_unitor,
          Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          Iso.refl_hom, Iso.refl_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_hom, whiskerRightIso_inv,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc,
          id_whiskerRight, whiskerLeft_id, Category.id_comp,
          Category.comp_id, $ls,*])
  | `(tactic| push_map2_vertical [$ls,*] $loc:location) =>
    `(tactic| set_option linter.unusedSimpArgs false in
        simp only [bicategoricalComp, bicategoricalIsoComp,
          BicategoricalCoherence.refl_iso,
          BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso,
          BicategoricalCoherence.assoc_iso,
          BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
          BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
          BicategoricalCoherence.right'_iso,
          PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_id,
          Pseudofunctor.map₂_associator, Pseudofunctor.map₂_left_unitor,
          Pseudofunctor.map₂_right_unitor,
          Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          Iso.refl_hom, Iso.refl_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_hom, whiskerRightIso_inv,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc,
          id_whiskerRight, whiskerLeft_id, Category.id_comp,
          Category.comp_id, $ls,*] $loc)

macro_rules
  | `(tactic| push_map2) => `(tactic| push_map2 [])
  | `(tactic| push_map2 $loc:location) => `(tactic| push_map2 [] $loc)
  | `(tactic| push_map2 [$ls,*]) =>
    `(tactic| set_option linter.unusedSimpArgs false in
        simp only [bicategoricalComp, bicategoricalIsoComp,
          BicategoricalCoherence.refl_iso,
          BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso,
          BicategoricalCoherence.assoc_iso,
          BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
          BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
          BicategoricalCoherence.right'_iso,
          PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_id,
          Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
          Pseudofunctor.map₂_associator, Pseudofunctor.map₂_left_unitor,
          Pseudofunctor.map₂_right_unitor,
          Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          Iso.refl_hom, Iso.refl_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_hom, whiskerRightIso_inv,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc,
          id_whiskerRight, whiskerLeft_id, Category.id_comp,
          Category.comp_id, $ls,*])
  | `(tactic| push_map2 [$ls,*] $loc:location) =>
    `(tactic| set_option linter.unusedSimpArgs false in
        simp only [bicategoricalComp, bicategoricalIsoComp,
          BicategoricalCoherence.refl_iso,
          BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso,
          BicategoricalCoherence.assoc_iso,
          BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
          BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
          BicategoricalCoherence.right'_iso,
          PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_id,
          Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
          Pseudofunctor.map₂_associator, Pseudofunctor.map₂_left_unitor,
          Pseudofunctor.map₂_right_unitor,
          Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          Iso.refl_hom, Iso.refl_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_hom, whiskerRightIso_inv,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc,
          id_whiskerRight, whiskerLeft_id, Category.id_comp,
          Category.comp_id, $ls,*] $loc)

/-! ### The driver -/

/-- The stage list. `extra` are caller-supplied lemmas spliced into
`push_map2`'s simp set — same escape hatch `functor_coherence [..]` offers.
-/
private def mkStages
    (extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM (Array (String × TSyntax `tactic)) := do
  let p ← `(tactic| push_map2 [$extra,*])
  return #[
    ("bicategory", ← `(tactic| (bicategory; done))),
    ("functor_coherence", ← `(tactic| (functor_coherence; done))),
    ("interchange'", ← `(tactic| interchange')),
    ("canonicalize_blocks; bicat_decide",
      ← `(tactic| (canonicalize_blocks; bicat_decide))),
    ("bicat_merge; bicat_decide",
      ← `(tactic| (bicat_merge; bicat_decide))),
    ("canonicalize_blocks; bicat_merge; bicat_decide",
      ← `(tactic| (canonicalize_blocks; bicat_merge; bicat_decide))),
    ("push_map2; bicat_decide", ← `(tactic| ($p; bicat_decide))),
    ("push_map2; canonicalize_blocks; bicat_decide",
      ← `(tactic| ($p; canonicalize_blocks; bicat_decide))),
    ("push_map2; bicat_merge; bicat_decide",
      ← `(tactic| ($p; bicat_merge; bicat_decide))),
    ("push_map2; canonicalize_blocks; bicat_merge; bicat_decide",
      ← `(tactic| ($p; canonicalize_blocks; bicat_merge; bicat_decide)))]

/-- Run the stages, returning the name of the one that closed the goal. -/
private def runStages
    (extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :
    TacticM (Option String) := withRelaxedTransparency do
  for (nm, t) in ← mkStages extra do
    let s ← saveState
    let ok ←
      try
        evalTactic t
        pure (← getUnsolvedGoals).isEmpty
      catch _ => pure false
    if ok then return some nm
    s.restore
  return none

/-- Try a fixed sequence of stages to close an equation of 2-cells using
coherence, interchange, inverse-pair cancellation, and `map₂` rules. The
stages can close some mixed goals that the individual tactics do not close.

`bicat_normalize [l₁, …]` splices caller-supplied lemmas into `push_map2`'s
simp set.

Failure message is CONSTANT so negative controls can pin it; use
`normalize_audit` or `bicat_normalize!` for stall report. -/
syntax "bicat_normalize" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `bicat_normalize`, reporting which stage closed the goal. -/
syntax "bicat_normalize?" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `bicat_normalize`, with full `normalize_audit` stall report inlined. -/
syntax "bicat_normalize!" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| bicat_normalize) => do
      unless (← runStages #[]).isSome do
        throwError "bicat_normalize: no stage closed the goal. Run \
`normalize_audit` for the layer-by-layer stall report, or \
`bicat_normalize!` to get it in this message."
  | `(tactic| bicat_normalize [$ls,*]) => do
      unless (← runStages ls).isSome do
        throwError "bicat_normalize: no stage closed the goal. Run \
`normalize_audit` for the layer-by-layer stall report, or \
`bicat_normalize!` to get it in this message."
  | `(tactic| bicat_normalize?) => do
      match ← runStages #[] with
      | some nm => logInfo m!"bicat_normalize? closed the goal with: {nm}"
      | none => throwError "bicat_normalize?: no stage closed the goal.\n\
{← auditReport}"
  | `(tactic| bicat_normalize? [$ls,*]) => do
      match ← runStages ls with
      | some nm => logInfo m!"bicat_normalize? closed the goal with: {nm}"
      | none => throwError "bicat_normalize?: no stage closed the goal.\n\
{← auditReport}"
  | `(tactic| bicat_normalize!) => do
      unless (← runStages #[]).isSome do
        throwError "bicat_normalize!: no stage closed the goal.\n\
{← auditReport}"
  | `(tactic| bicat_normalize! [$ls,*]) => do
      unless (← runStages ls).isSome do
        throwError "bicat_normalize!: no stage closed the goal.\n\
{← auditReport}"

end CategoryTheory.Normalize

end
