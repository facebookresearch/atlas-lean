/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.LatentGateTableFitCensus
public meta import MathlibExt.Complexity.LatentGateTableFitCensus

open GateFit
private def L (_ : Bool) := true
#guard localCount L L id == 0
#guard localCount L L L == 8
example : ways (.gate (.leaf L) (.leaf L)) L=8 := (census _ L).symm.trans (by decide)
private def emptyRow : Empty → Bool := Empty.elim
private def deep := Shape.gate (.gate (.leaf emptyRow) (.leaf emptyRow)) (.leaf emptyRow)
example : ways deep emptyRow=256 := by
  let _inst := domain deep
  rw [←(census deep emptyRow)]
  have all (x : Impl deep) : eval deep x=emptyRow := by funext i; exact i.elim
  rw [Finset.filter_true_of_mem (fun x _ => all x),Finset.card_univ]
  change Fintype.card (((Bool × Bool) → Bool) × ((((Bool × Bool) → Bool) × Unit × Unit) × Unit))=256
  have cardOp : Fintype.card ((Bool × Bool) → Bool)=16 := by decide
  simp [Fintype.card_prod,cardOp]
