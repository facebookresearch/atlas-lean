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

/-!
# Chance and embedding regressions

* A fair hidden coin followed by one decision cell: a constant plan gives each matching leaf
  mass `1/2`, and gives mass `0` to a leaf that answers the two states differently.
* The entry tree as an extensive form: information labels are tree positions, strategic
  payoffs of complete plans are the tree outcomes, and every cell is a single occurrence.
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

private def always (b : Bool) : ∀ i, PureStrategy Act i := fun _ _ => b

private def coinLeaf (c : Fin 2) (b : Bool) : coin.Leaf :=
  (Sigma.mk c (Sigma.mk b PUnit.unit) : Σ _ : Fin 2, Σ _ : Bool, PUnit)

private theorem coin_pure (b : Bool) :
    coin.pureDistribution (always b) =
      fair.bind fun c => PMF.pure (coinLeaf c b) := by
  simp only [coin, pureDistribution, behaviorDistribution, always]
  congr 1
  funext c
  erw [PMF.pure_bind, PMF.pure_map, PMF.pure_map]
  rfl

private theorem coinLeaf_inj {c c' : Fin 2} {b b' : Bool} (h : coinLeaf c b = coinLeaf c' b') :
    c = c' ∧ b = b' :=
  ⟨congrArg (fun x : Σ _ : Fin 2, Σ _ : Bool, PUnit => x.1) h,
    congrArg (fun x : Σ _ : Fin 2, Σ _ : Bool, PUnit => x.2.1) h⟩

private theorem coinLeaf_eq_iff {c c' : Fin 2} {b b' : Bool} :
    coinLeaf c b = coinLeaf c' b' ↔ c = c' ∧ b = b' :=
  ⟨coinLeaf_inj, fun ⟨hc, hb⟩ => hc ▸ hb ▸ rfl⟩

-- Each state reaches the planned action with mass one half.
example : coin.pureDistribution (always true) (coinLeaf 0 true) = 2⁻¹ := by
  rw [coin_pure, PMF.bind_apply, tsum_fintype]
  simp [PMF.pure_apply, coinLeaf_eq_iff, fair, PMF.ofFintype_apply]

-- A leaf answering the shared cell differently from the plan has mass zero.
example : coin.pureDistribution (always true) (coinLeaf 1 false) = 0 := by
  rw [coin_pure, PMF.bind_apply, tsum_fintype]
  simp [PMF.pure_apply, coinLeaf_eq_iff]

/-! ## The entry tree as an extensive form -/

private def entryTree : PerfectInfoGame (Fin 2) :=
  .node 0 (n := 1) ![PerfectInfoGame.leaf ![1, 3],
    PerfectInfoGame.node 1 (n := 1) ![PerfectInfoGame.leaf ![0, 0], PerfectInfoGame.leaf ![2, 1]]]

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
