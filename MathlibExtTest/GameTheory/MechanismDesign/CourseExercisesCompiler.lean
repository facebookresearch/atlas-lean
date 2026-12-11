/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
meta import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.FinEnum
import Mathlib.Tactic.NormNum

/-!
# Course exercises: compiled certificates (weeks 2 and 10)

* Week 10 independent problem: for two bidders with independent equally likely values `1` and
  `3`, the reserve-price-`3` auction earns `9/4`, and no real DSIC, ex-post individually rational
  rule (arbitrary real lotteries over no sale / bidder 0 / bidder 1 and signed real charges)
  earns more. The certificate is the per-bidder week-11 inequality: weight `1/2` on each
  low-type participation row, `1/4` on each high-to-low deviation row and `3/4` on the upper
  normalization of every profile except the all-low profile.
* Week 2 independent problem: a three-type table that satisfies all six cross inequalities.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesCompiler

open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
open MathlibExt.Analysis.Convex

abbrev T2 : Fin 2 → Type := fun _ => Fin 2
abbrev R2 : Type := Row T2 (Fin 3)
abbrev C2 : Type := Col T2 (Fin 3)

/-- Outcomes: `0` no sale, `1` bidder 0 wins, `2` bidder 1 wins; type `0` has value `1`, type
`1` has value `3`. -/
def bidderValue (i : Fin 2) (θ : Fin 2) (o : Fin 3) : ℚ :=
  if o.val = i.val + 1 then (if θ = 0 then 1 else 3) else 0

/-- Independent uniform prior; expected revenue `∑ r i, (1/4) t r i`. -/
def auction : Instance (Fin 2) T2 (Fin 3) ℚ where
  value := bidderValue
  outside _ _ := 0
  allowed _ _ := true
  prior _ := 1 / 4
  outcomeWeight _ _ := 0
  chargeWeight _ _ := 1 / 4

def dsicReq : Requirements := ⟨true, true, false, false⟩

/-- Reserve price `3`: a high bidder wins (bidder 0 first) and pays `3`; two low bidders keep
nothing. -/
def reserveQ (r : Profile T2) (o : Fin 3) : ℚ :=
  if r 0 = 1 then (if o = 1 then 1 else 0)
  else if r 1 = 1 then (if o = 2 then 1 else 0) else (if o = 0 then 1 else 0)

def reserveT (r : Profile T2) (i : Fin 2) : ℚ :=
  if (i = 0 ∧ r 0 = 1) ∨ (i = 1 ∧ r 0 = 0 ∧ r 1 = 1) then 3 else 0

def eR : R2 ≃ Fin (FinEnum.card R2) := FinEnum.equiv
def eC : C2 ≃ Fin (FinEnum.card C2) := FinEnum.equiv

def xRes : Fin (FinEnum.card C2) → ℚ := encode reserveQ reserveT ∘ eC.symm

/-- The dual certificate (see the module docstring). -/
def yRes : R2 → ℚ
  | .inl r => if r 0 = 0 ∧ r 1 = 0 then 0 else 3 / 4
  | .inr (.inr (.inr (.inl ⟨i, r, θ'⟩))) => if r i = 1 ∧ θ' = 0 then 1 / 4 else 0
  | .inr (.inr (.inr (.inr (.inl (i, r))))) => if r i = 0 then 1 / 2 else 0
  | _ => 0

def yResFin : Fin (FinEnum.card R2) → ℚ := yRes ∘ eR.symm

/-- **Week 10 independent problem: the certificate is accepted at gap `0`.** -/
theorem reserve_certificate_accepted :
    RationalLPCertificate.checksLPGap _ _ (finMatrix dsicReq auction eR eC)
      (finRhs dsicReq auction eR) (finObjective auction eC) xRes yResFin 0 = true := by
  decide +kernel

theorem realPoint_reserve_Q :
    decodeQ (realPoint eC xRes) = fun r o => (reserveQ r o : ℝ) := by
  funext r o
  simp [decodeQ, realPoint, xRes, encode]

theorem realPoint_reserve_T :
    decodeT (realPoint eC xRes) = fun r i => (reserveT r i : ℝ) := by
  funext r i
  simp only [decodeT, realPoint, xRes, Function.comp_apply, Equiv.symm_apply_apply, encode]
  push_cast
  exact max_zero_sub_max_neg_zero_eq_self _

/-- **Week 10 independent problem: `9/4` is optimal.** Among all real DSIC and ex-post IR rules
for the two-bidder instance (real lotteries, signed real charges) the reserve-price-`3` auction
maximizes expected revenue, and its expected revenue is `9/4`. Beating the ordinary second-price
auction (`3/2`) is not used. -/
theorem reserve_isOptimal :
    IsOptimalRule dsicReq (auction.map (Rat.castHom ℝ)) (fun r o => (reserveQ r o : ℝ))
        (fun r i => (reserveT r i : ℝ)) ∧
      objective (auction.map (Rat.castHom ℝ)) (fun r o => (reserveQ r o : ℝ))
        (fun r i => (reserveT r i : ℝ)) = 9 / 4 := by
  obtain ⟨hopt, -⟩ := optimalRule_of_checks_zero _ _ _ _ _ _ reserve_certificate_accepted
  obtain ⟨-, hobj⟩ := primal_of_checks _ _ _ _ _ _ 0 reserve_certificate_accepted
  rw [realPoint_reserve_Q, realPoint_reserve_T] at hopt hobj
  refine ⟨hopt, ?_⟩
  rw [hobj]
  have : finObjective auction eC ⬝ᵥ xRes = 9 / 4 := by decide +kernel
  rw [this]
  norm_num

abbrev ThreeTypes : Fin 1 → Type := fun _ => Fin 3

/-- The three reportable values `1, 2, 3` for a single item. Outcome `1` is sale. -/
def threeBuyer : Instance (Fin 1) ThreeTypes (Fin 2) ℚ where
  value _ s o := if o = 1 then ![1, 2, 3] s else 0
  outside _ _ := 0
  allowed _ _ := true
  prior _ := 1 / 3
  outcomeWeight _ _ := 0
  chargeWeight _ _ := 1 / 3

/-- The three reports have sale probabilities `0, 1/2, 1`, with the balance on no sale. -/
def threeQ (r : Profile ThreeTypes) (o : Fin 2) : ℚ :=
  let sale := (![0, 1 / 2, 1] : Fin 3 → ℚ) (r 0)
  if o = 1 then sale else 1 - sale

/-- Report-dependent charges are `0, 1/2, 3/2`. -/
def threeT (r : Profile ThreeTypes) (_ : Fin 1) : ℚ := ![0, 1 / 2, 3 / 2] (r 0)

/-- Utility at true type `s` when reporting `j` in the week-2 table. -/
def threeUtility (s j : Fin 3) : ℚ := utility threeBuyer threeQ threeT 0 s (fun _ => j)

/-- **Week 2 independent problem.** All six off-diagonal deviations and all three diagonal rows
satisfy the shared compiler's dominant-strategy inequalities for this allocation and charge. -/
theorem three_type_table_ic : IsDSIC threeBuyer threeQ threeT := by
  unfold IsDSIC
  decide +kernel

/-- The lowest type is indifferent between the two lowest reports, and the middle type is
indifferent between the two highest reports, with the true valuation fixed in both comparisons. -/
theorem three_type_table_ties :
    threeUtility 0 1 = threeUtility 0 0 ∧ threeUtility 1 2 = threeUtility 1 1 := by
  decide +kernel

end MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesCompiler
