/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.PairwiseHomoplasy

/-!
# Tests for refined incompatibility and the pairwise homoplasy index

Three tests of `refinedIncompatibilityAndPhi`: a four-sequence alignment of two binary sites with
all four gametes has positive refined incompatibility; two identical binary sites have refined
incompatibility zero and are compatible; and with two informative sites the integer window is
$k = 1$ for every width $w$.
-/

@[expose] public section

open WantedExt.Biology.PairwiseHomoplasyWanted

namespace DomainsTest.Biology.Phylogenetics.PairwiseHomoplasy

/-- Two binary sites on four sequences, `0011` and `0101`, with the gametes `00`, `01`, `10`
and `11`. -/
def fourGameteAlignment (x : Fin 4) (i : Fin 2) : Bool :=
  if i = 0 then decide (2 ≤ x.val) else decide (x.val % 2 = 1)

/-- Two identical binary sites on four sequences, `0011` and `0011`. -/
def identicalAlignment (x : Fin 4) (_ : Fin 2) : Bool :=
  decide (2 ≤ x.val)

/-- A binary site on four sequences with each state at least twice is parsimony informative. -/
theorem parsimonyInformative_of_two_two (σ : Fin 4 → Bool)
    (h0 : 2 ≤ (Finset.univ.filter fun x => σ x = false).card)
    (h1 : 2 ≤ (Finset.univ.filter fun x => σ x = true).card) : ParsimonyInformative σ :=
  ⟨false, true, Bool.false_ne_true, h0, h1⟩

theorem informativeSites_fourGameteAlignment :
    informativeSites fourGameteAlignment = Finset.univ := by
  refine Finset.eq_univ_of_forall fun i => ?_
  unfold informativeSites
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine parsimonyInformative_of_two_two _ ?_ ?_ <;> fin_cases i <;> decide

theorem informativeSites_identicalAlignment :
    informativeSites identicalAlignment = Finset.univ := by
  refine Finset.eq_univ_of_forall fun i => ?_
  unfold informativeSites
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine parsimonyInformative_of_two_two _ ?_ ?_ <;> fin_cases i <;> decide

/-- Two sites with all four gametes have positive refined incompatibility. -/
example (w : ℝ) :
    0 < refinedIncompatibility fourGameteAlignment
      (refinedIncompatibilityAndPhi fourGameteAlignment (by norm_num)
        (by rw [informativeSites_fourGameteAlignment]; decide) w).val 0 1 := by
  set R := refinedIncompatibilityAndPhi fourGameteAlignment (by norm_num)
    (by rw [informativeSites_fourGameteAlignment]; decide) w
  have hnn := (R.2.1 0 1).2.2.1
  have h4 := (R.2.1 0 1).2.2.2.2.2 fourGameteAlignment (Function.Embedding.refl Bool)
    (fun _ => rfl) (fun _ => rfl)
  have hfour : Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan.FourGametes
      fourGameteAlignment 0 1 := by decide
  have hne : refinedIncompatibility fourGameteAlignment R.val 0 1 ≠ 0 :=
    fun h => h4.1 h hfour
  omega

/-- Two identical binary sites have refined incompatibility zero, and are compatible. -/
example (w : ℝ) :
    refinedIncompatibility identicalAlignment
      (refinedIncompatibilityAndPhi identicalAlignment (by norm_num)
        (by rw [informativeSites_identicalAlignment]; decide) w).val 0 1 = 0 ∧
    JointCompatible (identicalAlignment · 0) (identicalAlignment · 1) := by
  set R := refinedIncompatibilityAndPhi identicalAlignment (by norm_num)
    (by rw [informativeSites_identicalAlignment]; decide) w
  have h4 := (R.2.1 0 1).2.2.2.2.2 identicalAlignment (Function.Embedding.refl Bool)
    (fun _ => rfl) (fun _ => rfl)
  have hnot : ¬ Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan.FourGametes
      identicalAlignment 0 1 := by decide
  have h0 := h4.2 hnot
  exact ⟨h0, (R.2.1 0 1).2.2.2.1.2 h0⟩

/-- With two informative sites, the window is $k = 1$, whatever the width $w$. -/
example (w : ℝ) : integerWindow (informativeSites fourGameteAlignment).card 2 w = 1 := by
  have h := (refinedIncompatibilityAndPhi fourGameteAlignment (by norm_num)
    (by rw [informativeSites_fourGameteAlignment]; decide) w).2.2
  dsimp only at h
  have hk := h.1
  have hkn := h.2.1
  rw [informativeSites_fourGameteAlignment, Finset.card_univ, Fintype.card_fin] at hk hkn ⊢
  omega

end DomainsTest.Biology.Phylogenetics.PairwiseHomoplasy
