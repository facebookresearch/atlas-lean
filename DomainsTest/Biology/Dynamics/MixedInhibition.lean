/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MixedInhibition

/-!
# Mixed-inhibition mechanism tests

Concrete checks of `massActionField_mixedNetwork` at positive rate constants and
non-degenerate concentrations, covering every component of the mass-action field, the
excluded steps, the no-product facts and the constants, plus the enzyme-conservation
corollary that the free-enzyme rate is minus the sum of the complex rates.

Sources: A. Pesaresi, "Mixed and non-competitive enzyme inhibition: underlying mechanisms
and mechanistic irrelevance of the formal two-site model", Journal of Enzyme Inhibition
and Medicinal Chemistry 38(1) (2023) 2245168, Introduction and Results Cases I and IV,
https://doi.org/10.1080/14756366.2023.2245168; J. Eilertsen, S. Schnell and S. Walcher,
Bulletin of Mathematical Biology 85 (2023) article 48,
https://doi.org/10.1007/s11538-023-01150-7 (the uncompetitive special case; locators from
arXiv:2211.10836v2, Section 6.2, Eqs. (64) and (65),
https://arxiv.org/abs/2211.10836v2).
-/

namespace DomainsTest.Biology.Dynamics.MixedInhibition

open WantedExt.Biology.MixedInhibitionWanted
open MathlibExt.Biology.Dynamics.MichaelisMenten (michaelisConstant substrateRate)

/-- Non-degenerate test concentrations: `s = 2`, `i = 3`, `e = 5`, `c = 7`, `y = 11`,
`z = 13`, `p = 17`. -/
private def testConc : Species → ℝ
  | .S => 2
  | .I => 3
  | .E => 5
  | .ES => 7
  | .EI => 11
  | .ESI => 13
  | .P => 17

/-- The theorem at test rates `k₁ = 1`, `kb = 2`, `k₂ = 3`, `k₃ = 5`, `kb₃ = 7`,
`k₄ = 11`, `kb₄ = 13` and `testConc`. -/
private theorem testInst :
    (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc) Species.S =
      substrateRate 1 2 (testConc Species.S) (testConc Species.ES)
        (testConc Species.E) ∧
    (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc) Species.I =
      inhibitorRate 5 7 11 13 (testConc Species.I) (testConc Species.E)
        (testConc Species.ES) (testConc Species.EI) (testConc Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc) Species.E =
      enzymeRate 1 2 3 5 7 11 13 (testConc Species.S) (testConc Species.I)
        (testConc Species.E) (testConc Species.ES) (testConc Species.EI)
        (testConc Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc) Species.ES =
      esComplexRate 1 2 3 11 13 (testConc Species.S) (testConc Species.I)
        (testConc Species.E) (testConc Species.ES) (testConc Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc) Species.EI =
      eiComplexRate 5 7 (testConc Species.I) (testConc Species.E)
        (testConc Species.EI) ∧
    (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc) Species.ESI =
      esiComplexRate 11 13 (testConc Species.I) (testConc Species.ES)
        (testConc Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc) Species.P =
      3 * testConc Species.ES ∧
    ¬ mixedNetwork.Reacts cxEIplusS cxESI ∧
    ¬ mixedNetwork.Reacts cxESI cxEIplusS ∧
    (∀ r, mixedNetwork.src r = cxESI → mixedNetwork.prod r Species.P = 0) ∧
    (∀ r, mixedNetwork.src r = cxEI → mixedNetwork.prod r Species.P = 0) ∧
    michaelisConstant 1 2 3 = (2 + 3) / 1 ∧
    dissocEI 5 7 = 7 / 5 ∧
    dissocESI 11 13 = 13 / 11 :=
  massActionField_mixedNetwork 1 2 3 5 7 11 13 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) testConc

example : (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc)
    Species.S = 4 := by
  obtain ⟨hS, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := testInst
  exact hS.trans (by norm_num [substrateRate, testConc])

example : (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc)
    Species.I = -60 := by
  obtain ⟨-, hI, -, -, -, -, -, -, -, -, -, -, -, -⟩ := testInst
  exact hI.trans (by norm_num [inhibitorRate, testConc])

example : (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc)
    Species.E = 27 := by
  obtain ⟨-, -, hE, -, -, -, -, -, -, -, -, -, -, -⟩ := testInst
  exact hE.trans (by norm_num [enzymeRate, esComplexRate, eiComplexRate,
    esiComplexRate, testConc])

example : (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc)
    Species.ES = -87 := by
  obtain ⟨-, -, -, hES, -, -, -, -, -, -, -, -, -, -⟩ := testInst
  exact hES.trans (by norm_num [esComplexRate, testConc])

example : (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc)
    Species.EI = -2 := by
  obtain ⟨-, -, -, -, hEI, -, -, -, -, -, -, -, -, -⟩ := testInst
  exact hEI.trans (by norm_num [eiComplexRate, testConc])

example : (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc)
    Species.ESI = 62 := by
  obtain ⟨-, -, -, -, -, hESI, -, -, -, -, -, -, -, -⟩ := testInst
  exact hESI.trans (by norm_num [esiComplexRate, testConc])

example : (mixedNetwork.massActionField (mixedRates 1 2 3 5 7 11 13) testConc)
    Species.P = 21 := by
  obtain ⟨-, -, -, -, -, -, hP, -, -, -, -, -, -, -⟩ := testInst
  exact hP.trans (by norm_num [testConc])

example : ¬ mixedNetwork.Reacts cxEIplusS cxESI := by
  obtain ⟨-, -, -, -, -, -, -, hn1, -, -, -, -, -, -⟩ := testInst
  exact hn1

example : ¬ mixedNetwork.Reacts cxESI cxEIplusS := by
  obtain ⟨-, -, -, -, -, -, -, -, hn2, -, -, -, -, -⟩ := testInst
  exact hn2

example : mixedNetwork.prod .unbindESI Species.P = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hnp1, -, -, -, -⟩ := testInst
  exact hnp1 .unbindESI rfl

example : mixedNetwork.prod .unbindI Species.P = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnp2, -, -, -⟩ := testInst
  exact hnp2 .unbindI rfl

example : michaelisConstant 1 2 3 = 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hKM, -, -⟩ := testInst
  exact hKM.trans (by norm_num)

example : dissocEI 5 7 = 7 / 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hKEI, -⟩ := testInst
  exact hKEI

example : dissocESI 11 13 = 13 / 11 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hKESI⟩ := testInst
  exact hKESI

/-- Enzyme conservation at the field level: the free-enzyme component plus the three
complex components vanish. -/
example (k₁ kb k₂ k₃ kb₃ k₄ kb₄ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk₃ : 0 < k₃) (hkb₃ : 0 < kb₃) (hk₄ : 0 < k₄) (hkb₄ : 0 < kb₄)
    (hkb : 0 ≤ kb) (x : Species → ℝ) :
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.E +
      (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x)
        Species.ES +
      (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x)
        Species.EI +
      (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x)
        Species.ESI = 0 := by
  obtain ⟨-, -, hE, hES, hEI, hESI, -, -, -, -, -, -, -, -⟩ :=
    massActionField_mixedNetwork k₁ kb k₂ k₃ kb₃ k₄ kb₄ hk₁ hk₂ hk₃ hkb₃ hk₄ hkb₄
      hkb x
  rw [hE, hES, hEI, hESI]
  simp only [enzymeRate, esComplexRate, eiComplexRate, esiComplexRate]
  ring

end DomainsTest.Biology.Dynamics.MixedInhibition
