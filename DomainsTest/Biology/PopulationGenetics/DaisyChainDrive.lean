/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.DaisyChainDrive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the daisy-chain drive inheritance model
-/

namespace DomainsTest.Biology.PopulationGenetics.DaisyChainDrive

open Domains.Biology.PopulationGenetics.DaisyChainDrive
open Allele

private noncomputable def mend (g : Sym2 Allele) (x : Allele) : ℝ :=
  Sym2.lift ⟨fun a b => (if a = x then 1 / 2 else 0) + (if b = x then 1 / 2 else 0),
    fun a b => by ring⟩ g

private noncomputable def conv (driven : Bool) (g g' : Sym2 Allele) : ℝ :=
  if driven then
    if g = s(W, W) ∨ g = s(W, R) then (if g' = s(R, R) then 1 else 0)
    else if g = s(W, D) then
      (if g' = s(D, D) then (1 : ℝ) / 2 else 0) + (if g' = s(D, R) then 1 / 2 else 0)
    else if g' = g then 1 else 0
  else if g' = g then 1 else 0

private noncomputable def gam (driven : Bool) (g : Sym2 Allele) (a : Allele) : ℝ :=
  ∑ g' : Sym2 Allele, conv driven g g' * mend g' a

private noncomputable def hap (G : Fin 2 → Sym2 Allele) (h : Fin 2 → Allele) : ℝ :=
  ∏ k : Fin 2, gam (if hk : (k : ℕ) + 1 < 2 then decide (D ∈ G ⟨(k : ℕ) + 1, hk⟩) else false)
    (G k) (h k)

private noncomputable def fit (G : Fin 2 → Sym2 Allele) : ℝ :=
  if R ∈ G 0 then 0 else ∏ k : Fin 2, if D ∈ G k then 1 - (1 : ℝ) / 10 else 1

-- A two-locus chain with homing probability `1 / 2` and a cost of `1 / 10` at each locus.
example : IsDaisyChainDrive 1 (1 / 2) (fun _ => 1 / 10) mend conv gam hap fit := by
  refine ⟨by norm_num, fun _ => by norm_num, fun a b x => by simp [mend], ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · intro g g'
    simp [conv]
  · intro g'
    simp [conv]
  · intro g'
    simp [conv]
  · intro g'
    norm_num [conv]
  · intro g hg g'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl <;> simp [conv]

private theorem univ_sym2 : (Finset.univ : Finset (Sym2 Allele)) =
    {s(W, W), s(W, D), s(W, R), s(D, D), s(D, R), s(R, R)} := by decide

-- A driven `WD` heterozygote transmits `D` with probability `(1 + H) / 2 = 3 / 4`,
-- `R` with probability `(1 - H) / 2 = 1 / 4`, and never `W`.
example : gam true s(W, D) D = 3 / 4 ∧ gam true s(W, D) R = 1 / 4 ∧ gam true s(W, D) W = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [gam, univ_sym2]
      norm_num [conv, mend, Sym2.lift_mk]

-- Without a drive allele above it, the same heterozygote segregates in Mendelian fashion.
example : gam false s(W, D) D = 1 / 2 ∧ gam false s(W, D) W = 1 / 2 := by
  refine ⟨?_, ?_⟩ <;>
    · rw [gam, univ_sym2]
      norm_num [conv, mend, Sym2.lift_mk]

-- A driven `WW` locus transmits only `R`, and a driven `WR` locus too.
example : gam true s(W, W) R = 1 ∧ gam true s(W, W) W = 0 ∧ gam true s(W, R) R = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [gam, univ_sym2]
      norm_num [conv, mend, Sym2.lift_mk]

-- The haplotype probability multiplies the two loci: the cargo locus `0` is driven by the `D`
-- at locus `1`, and the base locus `1` is not driven, so it segregates in Mendelian fashion.
example : hap ![s(W, D), s(W, D)] ![D, D] = 3 / 4 * (1 / 2) := by
  rw [hap, Fin.prod_univ_two]
  norm_num [gam, univ_sym2, conv, mend, Sym2.lift_mk]

-- Resistance at the cargo locus is dominant lethal, and the drive costs act independently.
example : fit ![s(W, R), s(W, W)] = 0 := by
  norm_num [fit, Fin.prod_univ_two]

example : fit ![s(W, D), s(W, D)] = (1 - (1 : ℝ) / 10) * (1 - (1 : ℝ) / 10) := by
  norm_num [fit, Fin.prod_univ_two]

end DomainsTest.Biology.PopulationGenetics.DaisyChainDrive
