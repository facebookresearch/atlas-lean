/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormPerfectInfo
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Chance and embedding regressions

* A fair hidden coin followed by one shared decision cell: a pure plan gives mass `1/2` to the
  leaves following its single action and `0` to the others, so no pure plan reaches both
  (heads, true) and (tails, false); with the cell split by coin face, a contingent plan does.
* The entry tree as an extensive form: information labels are tree positions, strategic
  payoffs of complete plans are the tree outcomes, and every cell is a single occurrence.
* A tree profile that stays out but prescribes an action at the unreached incumbent node: its
  complete plan reads both actions, reading back recovers it, and the off-path prescription
  changes the plan and the profile but not the payoff law.
* A non-root decision of a relabelled subtree is transported back along its action path, and
  its label loses exactly the root prefix.
-/

open MathlibExt.GameTheory ExtensiveFormGame

namespace ExtensiveFormPerfectInfoTests

/-! ## A fair hidden coin -/

private abbrev Cell : Unit → Type := fun _ => Unit
private abbrev Act : ∀ i, Cell i → Type := fun _ _ => Bool

/-- A fair coin on two hidden states. -/
private noncomputable def fair : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

private noncomputable def coin : ExtensiveFormGame Unit Cell Act :=
  .chance fair fun c =>
    .decision () () fun b => .terminal fun _ => (c.val : ℝ) + if b then 2 else 0

private def coinLeaf (c : Fin 2) (b : Bool) : coin.Leaf :=
  (Sigma.mk c (Sigma.mk b PUnit.unit) : Σ _ : Fin 2, Σ _ : Bool, PUnit)

private theorem coinLeaf_inj {c c' : Fin 2} {b b' : Bool} (h : coinLeaf c b = coinLeaf c' b') :
    c = c' ∧ b = b' :=
  ⟨congrArg (fun x : Σ _ : Fin 2, Σ _ : Bool, PUnit => x.1) h,
    congrArg (fun x : Σ _ : Fin 2, Σ _ : Bool, PUnit => x.2.1) h⟩

private theorem coinLeaf_eq_iff {c c' : Fin 2} {b b' : Bool} :
    coinLeaf c b = coinLeaf c' b' ↔ c = c' ∧ b = b' :=
  ⟨coinLeaf_inj, fun ⟨hc, hb⟩ => hc ▸ hb ▸ rfl⟩

private theorem coin_pure (σ : ∀ i, PureStrategy Act i) :
    coin.pureDistribution σ = fair.bind fun c => PMF.pure (coinLeaf c (σ () ())) := by
  simp only [coin, pureDistribution, behaviorDistribution]
  congr 1
  funext c
  erw [PMF.pure_bind, PMF.pure_map, PMF.pure_map]
  rfl

/-- Under any pure plan, a leaf has mass one half if it follows the plan's single action at the
shared cell, and mass zero otherwise, whichever coin face it records. -/
private theorem coin_mass (σ : ∀ i, PureStrategy Act i) (c : Fin 2) (b : Bool) :
    coin.pureDistribution σ (coinLeaf c b) = if b = σ () () then 2⁻¹ else 0 := by
  rw [coin_pure, PMF.bind_apply, tsum_fintype]
  fin_cases c <;> cases b <;> cases σ () () <;>
    simp [PMF.pure_apply, coinLeaf_eq_iff, fair, PMF.ofFintype_apply]

-- The leaf recording heads and the planned action has mass one half.
example : coin.pureDistribution (fun _ _ => true) (coinLeaf 0 true) = 2⁻¹ := by
  rw [coin_mass]
  rfl

-- With one shared cell, no pure plan gives positive mass to both (heads, true) and
-- (tails, false): that would require different replies at the same cell.
example (σ : ∀ i, PureStrategy Act i) :
    ¬ (coin.pureDistribution σ (coinLeaf 0 true) ≠ 0 ∧
      coin.pureDistribution σ (coinLeaf 1 false) ≠ 0) := by
  rintro ⟨h0, h1⟩
  rw [coin_mass] at h0 h1
  cases hσ : σ () () <;> simp [hσ] at h0 h1

/-! ## Split cells permit the contingent reply -/

private noncomputable def splitCoin : ExtensiveFormGame Unit (fun _ => Fin 2) (fun _ _ => Bool) :=
  .chance fair fun c => .decision () c fun b => .terminal fun _ => (c.val : ℝ) + if b then 2 else 0

private def splitLeaf (c : Fin 2) (b : Bool) : splitCoin.Leaf :=
  (Sigma.mk c (Sigma.mk b PUnit.unit) : Σ _ : Fin 2, Σ _ : Bool, PUnit)

private theorem splitLeaf_eq_iff {c c' : Fin 2} {b b' : Bool} :
    splitLeaf c b = splitLeaf c' b' ↔ c = c' ∧ b = b' :=
  ⟨fun h => ⟨congrArg (fun x : Σ _ : Fin 2, Σ _ : Bool, PUnit => x.1) h,
    congrArg (fun x : Σ _ : Fin 2, Σ _ : Bool, PUnit => x.2.1) h⟩,
    fun ⟨hc, hb⟩ => hc ▸ hb ▸ rfl⟩

/-- Reply `true` after heads and `false` after tails. -/
private def contingent : ∀ i, PureStrategy (fun (_ : Unit) (_ : Fin 2) => Bool) i :=
  fun _ c => decide (c = 0)

private theorem split_pure :
    splitCoin.pureDistribution contingent =
      fair.bind fun c => PMF.pure (splitLeaf c (decide (c = 0))) := by
  simp only [splitCoin, pureDistribution, behaviorDistribution]
  congr 1
  funext c
  erw [PMF.pure_bind, PMF.pure_map, PMF.pure_map]
  rfl

example : splitCoin.pureDistribution contingent (splitLeaf 0 true) = 2⁻¹ ∧
    splitCoin.pureDistribution contingent (splitLeaf 1 false) = 2⁻¹ := by
  rw [split_pure, PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
  simp [Fin.sum_univ_two, PMF.pure_apply, splitLeaf_eq_iff, fair, PMF.ofFintype_apply]

/-! ## The entry tree as an extensive form -/

private def incChild : Fin (1 + 1) → PerfectInfoGame (Fin 2) :=
  ![PerfectInfoGame.leaf ![0, 0], PerfectInfoGame.leaf ![2, 1]]

private def rootChild : Fin (1 + 1) → PerfectInfoGame (Fin 2) :=
  ![PerfectInfoGame.leaf ![1, 3], PerfectInfoGame.node 1 incChild]

private def entryTree : PerfectInfoGame (Fin 2) := .node 0 rootChild

-- Information labels are positions of the tree.
example : entryTree.toExtensiveForm.rootLabel = some ⟨0, none⟩ := rfl
example : (entryTree.toExtensiveForm.subtreeAt (some ⟨1, none⟩)).rootLabel =
    some ⟨1, some ⟨1, none⟩⟩ := rfl

-- Strategic payoffs of complete plans are the tree outcomes of the induced profiles.
example : entryTree.toExtensiveForm.toStrategicGame.payoff 0 (fun _ _ => Fin.last _) = 2 := by
  rw [PerfectInfoGame.toStrategicGame_payoff_toExtensiveForm]
  rfl

example : entryTree.toExtensiveForm.toStrategicGame.payoff 1 (fun _ _ => 0) = 3 := by
  rw [PerfectInfoGame.toStrategicGame_payoff_toExtensiveForm]
  rfl

-- Each cell of the embedded tree is a single occurrence, so every occurrence is a subgame root.
example : entryTree.toExtensiveForm.IsPerfectInformation :=
  PerfectInfoGame.isPerfectInformation_toExtensiveForm _

example : entryTree.toExtensiveForm.IsSubgameRoot (some ⟨1, none⟩) :=
  PerfectInfoGame.isSubgameRoot_toExtensiveForm _ _

/-! ## From tree profiles to complete plans -/

private def incSub : ∀ k, PerfectInfoGame.Profile (incChild k)
  | 0 => .leaf ![0, 0]
  | 1 => .leaf ![2, 1]

private def rootSub (b : Fin 2) : ∀ k, PerfectInfoGame.Profile (rootChild k)
  | 0 => .leaf ![1, 3]
  | 1 => .node 1 incChild b incSub

/-- The entrant stays out (action `0`); the incumbent's unreached decision prescribes `b`. -/
private def outThen (b : Fin 2) : PerfectInfoGame.Profile entryTree :=
  .node 0 rootChild 0 (rootSub b)

/-- The incumbent's position: action `1` at the root, then the incumbent's own node. -/
private def incPos : entryTree.Position := some ⟨1, none⟩

-- The converted plan reads the root action and the unreached incumbent's prescription.
example : (outThen 1).toPlan 0 none = 0 := rfl
example : (outThen 1).toPlan 1 incPos = 1 := rfl

-- Reading the plan back recovers the profile, off-path prescription included.
example : PerfectInfoGame.Profile.ofPlan entryTree (outThen 1).toPlan = outThen 1 :=
  PerfectInfoGame.Profile.ofPlan_toPlan _

-- The point mass sits at the payoff vector of staying out.
example : entryTree.toExtensiveForm.payoffLaw (outThen 1).toPlan = PMF.pure ![1, 3] :=
  PerfectInfoGame.payoffLaw_toExtensiveForm_toPlan _

-- The two off-path prescriptions give the same payoff law but different plans and profiles.
example : entryTree.toExtensiveForm.payoffLaw (outThen 0).toPlan =
    entryTree.toExtensiveForm.payoffLaw (outThen 1).toPlan := by
  rw [PerfectInfoGame.payoffLaw_toExtensiveForm_toPlan,
    PerfectInfoGame.payoffLaw_toExtensiveForm_toPlan]
  rfl

example : (outThen 0).toPlan ≠ (outThen 1).toPlan := fun h =>
  absurd (congrFun (congrFun h 1) incPos) (by decide)

example : outThen 0 ≠ outThen 1 := fun h =>
  absurd (congrFun (congrFun (congrArg PerfectInfoGame.Profile.toPlan h) 1) incPos) (by decide)

/-! ## Transporting a non-root occurrence back through relabelling -/

private def lastChild : Fin (1 + 1) → PerfectInfoGame (Fin 2) :=
  ![PerfectInfoGame.leaf ![1, 0], PerfectInfoGame.leaf ![0, 1]]

private def midChild : Fin (1 + 1) → PerfectInfoGame (Fin 2) :=
  ![PerfectInfoGame.leaf ![0, 0], PerfectInfoGame.node 0 lastChild]

private def deepChild : Fin (1 + 1) → PerfectInfoGame (Fin 2) :=
  ![PerfectInfoGame.leaf ![1, 1], PerfectInfoGame.node 1 midChild]

private def deepTree : PerfectInfoGame (Fin 2) := .node 0 deepChild

/-- The subtree after action `1` at the root, and its positions placed in the whole tree. -/
private abbrev deepSub : PerfectInfoGame (Fin 2) := .node 1 midChild

private abbrev deepPrefix : ∀ _ : Fin 2, deepSub.Position → deepTree.Position :=
  fun _ p => some ⟨1, p⟩

/-- Player 0's last decision, as an occurrence of the relabelled subtree. -/
private def lastOcc :
    (deepSub.toExtensiveForm.relabel (A' := deepTree.Act) deepPrefix).Occurrence :=
  some ⟨1, none⟩

-- The occurrence is transported along the same action path.
example :
    unrelabelOcc (A' := deepTree.Act) deepPrefix deepSub.toExtensiveForm lastOcc = some ⟨1, none⟩ :=
  rfl

-- Its label in the relabelled subtree is its position in the whole tree; after transport the
-- label is the position inside the subtree, and the two differ exactly by the root prefix.
example : ((deepSub.toExtensiveForm.relabel (A' := deepTree.Act) deepPrefix).subtreeAt
    lastOcc).rootLabel = some ⟨0, some ⟨1, some ⟨1, none⟩⟩⟩ := rfl

example : (deepSub.toExtensiveForm.subtreeAt
    (unrelabelOcc (A' := deepTree.Act) deepPrefix deepSub.toExtensiveForm lastOcc)).rootLabel =
      some ⟨0, some ⟨1, none⟩⟩ := rfl

example : ((deepSub.toExtensiveForm.relabel (A' := deepTree.Act) deepPrefix).subtreeAt
    lastOcc).rootLabel =
      (deepSub.toExtensiveForm.subtreeAt (unrelabelOcc (A' := deepTree.Act) deepPrefix
        deepSub.toExtensiveForm lastOcc)).rootLabel.map fun x => ⟨x.1, deepPrefix x.1 x.2⟩ :=
  rootLabel_subtreeAt_relabel (A' := deepTree.Act) deepPrefix deepSub.toExtensiveForm lastOcc

end ExtensiveFormPerfectInfoTests

#print axioms MathlibExt.GameTheory.ExtensiveFormGame.payoffLaw_relabel
#print axioms MathlibExt.GameTheory.PerfectInfoGame.Profile.ofPlan_toPlan
#print axioms MathlibExt.GameTheory.PerfectInfoGame.payoffLaw_toExtensiveForm
#print axioms MathlibExt.GameTheory.PerfectInfoGame.payoffLaw_toExtensiveForm_toPlan
#print axioms MathlibExt.GameTheory.PerfectInfoGame.toStrategicGame_payoff_toExtensiveForm
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.unrelabelOcc_injective
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.rootLabel_subtreeAt_relabel
#print axioms MathlibExt.GameTheory.ExtensiveFormGame.IsPerfectInformation.relabel
#print axioms MathlibExt.GameTheory.PerfectInfoGame.isPerfectInformation_toExtensiveForm
#print axioms MathlibExt.GameTheory.PerfectInfoGame.isSubgameRoot_toExtensiveForm
