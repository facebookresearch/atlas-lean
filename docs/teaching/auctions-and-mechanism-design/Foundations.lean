/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
import MathlibExt.GameTheory.MechanismDesign.UniformTwoReserve
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Simulate a particular equilibrium, including transfers

An indirect auction interprets each nonnegative announced number as half a bid and runs
Vickrey on the decoded bids. The optimal announcement is half the private value. Forgetting
to transform the messages preserves the winner but changes the winner's realized charge.
-/

namespace AtlasTeaching.Auctions.Foundations

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open scoped NNReal

private abbrev Profile := Fin 2 → ℝ≥0
private abbrev Outcome := (Fin 2 → ℝ) × (Fin 2 → ℝ)

-- An actual quasilinear outcome: the three agents receive one unit each, at the listed charges.
example : (fun i : Fin 3 ↦ quasilinearUtility i (![5, 3, 0] i)
    ((fun _ ↦ 1), ![2, -1, 1])) = ![3, 4, -1] ∧ (∑ i : Fin 3, (![2, -1, 1] i : ℝ)) = 2 := by
  constructor
  · funext i
    fin_cases i <;> norm_num [quasilinearUtility]
  · norm_num [Fin.sum_univ_three]

private def double (b : Profile) : Profile := fun j ↦ 2 * b j
private noncomputable def halve (_ : Fin 2) (v : ℝ≥0) : ℝ≥0 := v / 2
private noncomputable def auction (b : Profile) : Outcome := (vickrey 2).toDirect (double b)

private lemma decode_update (b : Profile) (i : Fin 2) (r : ℝ≥0) :
    double (Function.update b i r) = Function.update (double b) i (2 * r) := by
  funext j
  by_cases h : j = i <;> simp [double, Function.update, h]

private lemma doubled_half (v : ℝ≥0) : 2 * (v / 2) = v := by ring

private lemma half_dominates : IsDominantStrategyProfile quasilinearUtility auction halve := by
  intro i v b r
  have hds := (isDSIC_iff_isDominantStrategyIncentiveCompatible (vickrey 2)).mp vickrey_isDSIC
  have hh := hds i (Function.update (double b) i v) (2 * r)
  change quasilinearUtility i v ((vickrey 2).toDirect (double (Function.update b i r))) ≤
    quasilinearUtility i v ((vickrey 2).toDirect (double (Function.update b i (halve i v))))
  rw [decode_update, decode_update, halve, doubled_half]
  simpa only [Function.update_self, Function.update_idem] using hh

private lemma direct_eq (θ : Profile) :
    auction (fun j ↦ halve j (θ j)) = (vickrey 2).toDirect θ := by
  unfold auction
  congr 1
  funext j
  exact doubled_half _

-- The revelation witness is truthful at every profile, not merely at the worked values below.
example : IsDominantStrategyIncentiveCompatible quasilinearUtility
    (fun θ : Profile ↦ auction (fun j ↦ halve j (θ j))) :=
  revelationPrinciple_dominantStrategy half_dominates

example (θ : Profile) : (auction (fun j ↦ halve j (θ j))).1 ∈ unitVectors (Fin 2) := by
  rw [direct_eq]
  exact (vickrey 2).alloc_mem _ (fun j ↦ (θ j).coe_nonneg)

-- Double the messages, and the two-bidder second price is twice the highest other message.
example (x : Profile) : vickreyPrice (fun j ↦ ((double x j : ℝ≥0) : ℝ)) =
    2 * min ((x 0 : ℝ≥0) : ℝ) ((x 1 : ℝ≥0) : ℝ) := by
  rw [vickreyPrice_finTwo]
  simp only [double, NNReal.coe_mul, NNReal.coe_ofNat]
  exact (mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2)).symm

private lemma pay_two (x : Profile) (i : Fin 2) : ((vickrey 2).toDirect x).2 i =
    (if (if x 1 ≤ x 0 then (0 : Fin 2) else 1) = i then min (x 0 : ℝ) (x 1 : ℝ) else 0) := by
  change (Pi.single (M := fun _ : Fin 2 ↦ ℝ) (vickreyWinner (fun j ↦ (x j : ℝ)))
    (vickreyPrice (fun j ↦ (x j : ℝ)))) i = _
  rw [vickreyWinner_finTwo, vickreyPrice_finTwo, Pi.single_apply]
  by_cases hi : x 1 ≤ x 0 <;> simp [hi, NNReal.coe_le_coe, eq_comm]

private noncomputable def values : Profile := ![3/10, 7/10]

example : (auction (fun j ↦ halve j (values j))).2 = ![0, 3/10] ∧
    (auction values).2 = ![0, 6/10] := by
  constructor <;> funext i
  · rw [direct_eq, pay_two]
    fin_cases i <;> norm_num [values]
  · unfold auction
    rw [pay_two]
    fin_cases i <;> norm_num [values, double]

-- The other report is held fixed while utility is evaluated at the *true* value 3/10.
example : (vickrey 2).utility 0 (3/10) ![3/10, 7/10] = 0 ∧
    (vickrey 2).utility 0 (3/10) ![9/10, 7/10] = -(4/10) := by
  norm_num [vickrey_utility, vickreyUtility, vickreyWinner_finTwo, vickreyPrice_finTwo]

-- In ordinary Vickrey, halving is not a dominant strategy: against 4/5 one should bid 1.
example : (vickrey 2).utility 0 1 ![1/2, 4/5] < (vickrey 2).utility 0 1 ![1, 4/5] := by
  norm_num [vickrey_utility, vickreyUtility, vickreyWinner_finTwo, vickreyPrice_finTwo]

-- With constant utilities all four action pairs are equilibria; simulating one need not
-- reproduce a different equilibrium's outcome.
example (s : ∀ _ : Fin 2, Unit → Bool) :
    IsDominantStrategyProfile (fun (_ : Fin 2) (_ : Unit) (_ : Fin 2 → Bool) ↦ (0 : ℝ)) id s := by
  intro i t x a
  exact le_rfl

example : (fun _ : Fin 2 ↦ (fun (_ : Unit) ↦ false) ()) ≠ (fun _ ↦ true) := by
  intro h
  have e := congrFun h 0
  contradiction

end AtlasTeaching.Auctions.Foundations
