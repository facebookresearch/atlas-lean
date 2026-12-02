/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFormula
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Modulus amplification of formula model counts

Count-preserving sum and product operations on Boolean formulas realize the polynomial
`4a^3 + 3a^4` on their numbers of satisfying assignments. Iteration separates even and odd
counts modulo the prescribed power of two without evaluating the input formula.

## References

* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, January 2007 draft,
  §9.3.3, Lemma 9.19 and its proof, <https://theory.cs.princeton.edu/complexity/book.pdf#page=199>.
-/

open scoped BigOperators

@[expose] public section

namespace Cslib.Complexity.ParityModulusAmplification

/-- A formula together with the size of its assignment universe, including unused variables. -/
structure Formula where
  /-- The number of Boolean variables. -/
  arity : ℕ
  /-- The unquantified formula evaluated on all assignments to these variables. -/
  body : BooleanFormula arity

/-- The number of assignments that make the formula true. -/
def modelCount (f : Formula) : ℕ :=
  ∑ u : Fin f.arity → Bool, if f.body.eval u then 1 else 0

/-- Formula size charged for the explicit variable universe as well as gates and a root. -/
def weight (f : Formula) : ℕ := f.arity + f.body.size + 1

private def split (n m : ℕ) : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) where
  toFun σ := (fun i => σ (Fin.castAdd m i), fun j => σ (Fin.natAdd n j))
  invFun p := Fin.addCases p.1 p.2
  left_inv σ := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv p := by
    apply Prod.ext <;> funext j <;> simp

private def singleBit : (Fin 1 → Bool) ≃ Bool where
  toFun σ := σ 0
  invFun b := fun _ => b
  left_inv σ := funext fun i => congrArg σ (Subsingleton.elim 0 i)
  right_inv _ := rfl

/-- Replace each variable by the variable at its new index, without copying extra gates. -/
def rename {n m : ℕ} (f : BooleanFormula n) (ι : Fin n → Fin m) : BooleanFormula m :=
  f.subst (fun i => .input (ι i))

private theorem eval_rename {n m : ℕ} (f : BooleanFormula n) (ι : Fin n → Fin m)
    (σ : Fin m → Bool) : (rename f ι).eval σ = f.eval (σ ∘ ι) :=
  f.eval_subst _ _

private theorem size_rename_le {n m : ℕ} (f : BooleanFormula n) (ι : Fin n → Fin m) :
    (rename f ι).size ≤ f.size := by
  simpa [rename] using f.size_subst_le_tight (fun i => .input (ι i)) 0 (fun _ => Nat.zero_le _)

/-- Require each of the designated variables to be false. -/
def zeroTests {n m : ℕ} (ι : Fin n → Fin m) : BooleanFormula m :=
  (List.finRange n).foldr (fun i g => .and (.not (.input (ι i))) g) (.const true)

private theorem eval_foldr_zeros {n m : ℕ} (ι : Fin n → Fin m) (σ : Fin m → Bool)
    (xs : List (Fin n)) :
    (xs.foldr (fun i (g : BooleanFormula m) =>
      .and (.not (.input (ι i))) g) (.const true)).eval σ = true ↔
      ∀ i ∈ xs, σ (ι i) = false := by
  induction xs with
  | nil => simp [BooleanFormula.eval]
  | cons i xs ih => simp [BooleanFormula.eval, ih]

private theorem eval_zeroTests {n m : ℕ} (ι : Fin n → Fin m) (σ : Fin m → Bool) :
    (zeroTests ι).eval σ = true ↔ ∀ i, σ (ι i) = false := by
  simpa [zeroTests] using eval_foldr_zeros ι σ (List.finRange n)

private theorem size_foldr_zeros {n m : ℕ} (ι : Fin n → Fin m) (xs : List (Fin n)) :
    (xs.foldr (fun i (g : BooleanFormula m) =>
      .and (.not (.input (ι i))) g) (.const true)).size = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [BooleanFormula.size, ih]; omega

private theorem size_zeroTests {n m : ℕ} (ι : Fin n → Fin m) :
    (zeroTests ι).size = 2 * n := by
  simpa [zeroTests] using size_foldr_zeros ι (List.finRange n)

/-- Conjoin two formulas on disjoint sets of variables. -/
def multiply (f g : Formula) : Formula :=
  ⟨f.arity + g.arity,
    .and (rename f.body (Fin.castAdd g.arity)) (rename g.body (Fin.natAdd f.arity))⟩

/-- Select one of two formulas on disjoint variables. Force all variables in the inactive
branch to be false so that each satisfying assignment of the selected branch contributes once. -/
def add (f g : Formula) : Formula :=
  let l (i : Fin f.arity) := Fin.castAdd 1 (Fin.castAdd g.arity i)
  let r (j : Fin g.arity) := Fin.castAdd 1 (Fin.natAdd f.arity j)
  let s : BooleanFormula (f.arity + g.arity + 1) := .input (Fin.natAdd (f.arity + g.arity) 0)
  ⟨f.arity + g.arity + 1,
    .or (.and (.not s) (.and (rename f.body l) (zeroTests r)))
      (.and s (.and (zeroTests l) (rename g.body r)))⟩

private theorem sum_eq_ite {α : Type*} [Fintype α] [DecidableEq α] (v : α) :
    (∑ a : α, if a = v then (1 : ℕ) else 0) = 1 := by simp

/-- The disjoint-variable conjunction multiplies the two model counts. -/
theorem modelCount_multiply (f g : Formula) :
    modelCount (multiply f g) = modelCount f * modelCount g := by
  classical
  let a (u : Fin (f.arity + g.arity) → Bool) : ℕ :=
    if (multiply f g).body.eval u then 1 else 0
  calc
    modelCount (multiply f g) = ∑ p, a ((split f.arity g.arity).symm p) :=
      ((split f.arity g.arity).symm.sum_comp a).symm
    _ = modelCount f * modelCount g := ?_
  simp only [a, Fintype.sum_prod_type, multiply, BooleanFormula.eval, eval_rename]
  have forma (u : Fin f.arity → Bool) (v : Fin g.arity → Bool) :
      (if f.body.eval (((split f.arity g.arity).symm (u, v)) ∘ Fin.castAdd g.arity) &&
        g.body.eval (((split f.arity g.arity).symm (u, v)) ∘ Fin.natAdd f.arity) then
        (1 : ℕ) else 0) =
      (if f.body.eval u then 1 else 0) * (if g.body.eval v then 1 else 0) := by
    have hl : ((split f.arity g.arity).symm (u, v)) ∘ Fin.castAdd g.arity = u := by
      funext j; simp [split]
    have hr : ((split f.arity g.arity).symm (u, v)) ∘ Fin.natAdd f.arity = v := by
      funext j; simp [split]
    rw [hl, hr]
    cases f.body.eval u <;> cases g.body.eval v <;> simp
  simp_rw [forma]
  rw [modelCount, modelCount, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm

private theorem sum_separate {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℕ) (b : β → ℕ) :
    (∑ x, ∑ y, a x * b y) = (∑ x, a x) * ∑ y, b y := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm

private def tagged (n m : ℕ) :
    (Bool × ((Fin n → Bool) × (Fin m → Bool))) ≃ (Fin (n + m + 1) → Bool) :=
  (Equiv.prodComm _ _).trans <|
    (Equiv.prodCongr (split n m).symm singleBit.symm).trans (split (n + m) 1).symm

private theorem eval_add_tagged (f g : Formula) (b : Bool)
    (u : Fin f.arity → Bool) (v : Fin g.arity → Bool) :
    (add f g).body.eval (tagged f.arity g.arity (b, (u, v))) = true ↔
      if b then u = (fun _ => false) ∧ g.body.eval v = true
      else f.body.eval u = true ∧ v = (fun _ => false) := by
  cases b <;> simp [tagged, split, singleBit, add, BooleanFormula.eval, eval_rename,
    eval_zeroTests, Function.comp_def, funext_iff]

/-- The selector sum adds the two model counts without multiplicity from inactive variables. -/
theorem modelCount_add (f g : Formula) : modelCount (add f g) = modelCount f + modelCount g := by
  classical
  let a (u : Fin (f.arity + g.arity + 1) → Bool) : ℕ :=
    if (add f g).body.eval u then 1 else 0
  have hf (u : Fin f.arity → Bool) (v : Fin g.arity → Bool) :
      a (tagged f.arity g.arity (false, (u, v))) =
        (if f.body.eval u then 1 else 0) * (if v = (fun _ => false) then 1 else 0) := by
    simp only [a, eval_add_tagged]
    by_cases h1 : f.body.eval u = true <;> by_cases h2 : v = (fun _ => false) <;>
      simp [h1, h2]
  have hg (u : Fin f.arity → Bool) (v : Fin g.arity → Bool) :
      a (tagged f.arity g.arity (true, (u, v))) =
        (if u = (fun _ => false) then 1 else 0) * (if g.body.eval v then 1 else 0) := by
    simp only [a, eval_add_tagged]
    by_cases h1 : u = (fun _ => false) <;> by_cases h2 : g.body.eval v = true <;>
      simp [h1, h2]
  calc
    modelCount (add f g) = ∑ p, a (tagged f.arity g.arity p) :=
      ((tagged f.arity g.arity).sum_comp a).symm
    _ = modelCount g + modelCount f := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fintype.sum_prod_type, hf, hg]
      have h1 := sum_separate (fun u : Fin f.arity → Bool => if u = fun _ => false then 1 else 0)
        (fun v : Fin g.arity → Bool => if g.body.eval v then 1 else 0)
      have h2 := sum_separate (fun u : Fin f.arity → Bool => if f.body.eval u then 1 else 0)
        (fun v : Fin g.arity → Bool => if v = fun _ => false then 1 else 0)
      exact (congrArg₂ Nat.add h1 h2).trans (by rw [sum_eq_ite, sum_eq_ite, one_mul, mul_one]; rfl)
    _ = _ := Nat.add_comm ..

private theorem weight_multiply (f g : Formula) :
    weight (multiply f g) ≤ weight f + weight g := by
  have hl := size_rename_le f.body (Fin.castAdd g.arity)
  have hr := size_rename_le g.body (Fin.natAdd f.arity)
  unfold weight multiply
  simp only [BooleanFormula.size]
  omega

private theorem weight_add (f g : Formula) : weight (add f g) ≤ 4 * (weight f + weight g) := by
  let l (i : Fin f.arity) := Fin.castAdd 1 (Fin.castAdd g.arity i)
  let r (j : Fin g.arity) := Fin.castAdd 1 (Fin.natAdd f.arity j)
  have hl := size_rename_le f.body l
  have hr := size_rename_le g.body r
  dsimp only [l, r] at hl hr
  unfold weight add
  simp only [BooleanFormula.size, size_zeroTests]
  omega

/-- A formula with one model for each of the four assignments to two variables. -/
def fourChoices : Formula := ⟨2, .const true⟩

/-- A formula that excludes exactly one of the four assignments to two variables. -/
def threeChoices : Formula := ⟨2, .not (.and (.input 0) (.input 1))⟩

private theorem count_fourChoices : modelCount fourChoices = 4 := by decide +kernel
private theorem count_threeChoices : modelCount threeChoices = 3 := by decide +kernel

/-- One count-amplification round, using independent copies in all products. -/
def round (f : Formula) : Formula :=
  let square := multiply f f
  let cube := multiply square f
  let fourth := multiply square square
  add (multiply fourChoices cube) (multiply threeChoices fourth)

/-- One round maps the model count `a` to `4a³ + 3a⁴`. -/
theorem modelCount_round (f : Formula) :
    modelCount (round f) = 4 * modelCount f ^ 3 + 3 * modelCount f ^ 4 := by
  simp only [round, modelCount_add, modelCount_multiply, count_fourChoices, count_threeChoices]
  ring

/-- Repeat the formula construction `r` times without testing any assignment. -/
def iterate : ℕ → Formula → Formula
  | 0, f => f
  | r + 1, f => round (iterate r f)

/-- The target residue is `-1` for odd counts and `0` for even counts. -/
def parityResidue (a : ℕ) : ℤ := if a % 2 = 1 then -1 else 0

private theorem residue_mod_two (a : ℕ) : (a : ℤ) ≡ parityResidue a [ZMOD 2] := by
  unfold parityResidue Int.ModEq
  split <;> omega

private theorem lift_zero (a d : ℤ) (h : a ≡ 0 [ZMOD d]) :
    4 * a ^ 3 + 3 * a ^ 4 ≡ 0 [ZMOD d ^ 2] := by
  have hd : d ∣ a := by simpa using h.symm.dvd
  obtain ⟨q, rfl⟩ := hd
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(4 * d * q ^ 3 + 3 * d ^ 2 * q ^ 4), ?_⟩
  ring

private theorem lift_neg_one (a d : ℤ) (h : a ≡ -1 [ZMOD d]) :
    4 * a ^ 3 + 3 * a ^ 4 ≡ -1 [ZMOD d ^ 2] := by
  have hd : d ∣ a + 1 := by simpa using h.symm.dvd
  obtain ⟨q, hq⟩ := hd
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(q ^ 2 * (3 * a ^ 2 - 2 * a + 1)), ?_⟩
  have ha : a = d * q - 1 := by omega
  rw [ha]
  ring

/-- After `r` rounds, the model count has the parity-dependent residue modulo `2^(2^r)`. -/
theorem modelCount_iterate_modEq (f : Formula) (r : ℕ) :
    (modelCount (iterate r f) : ℤ) ≡ parityResidue (modelCount f) [ZMOD (2 : ℤ) ^ (2 ^ r)] := by
  induction r with
  | zero => simpa [iterate] using residue_mod_two (modelCount f)
  | succ r ih =>
    rw [iterate, modelCount_round, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, pow_succ (2 : ℕ), pow_mul]
    by_cases h : modelCount f % 2 = 1
    · simp only [parityResidue, ite_eq_left h] at ih ⊢
      exact lift_neg_one _ _ ih
    · simp only [parityResidue, ite_eq_right h] at ih ⊢
      exact lift_zero _ _ ih

/-- Amplify the formula to distinguish parity modulo `2^(m+1)` using `⌈log₂(m+1)⌉` rounds. -/
def amplify (f : Formula) (m : ℕ) : Formula := iterate (Nat.clog 2 (m + 1)) f

/-- The amplified formula has model count `-1` modulo `2^(m+1)` when the original
count is odd, and `0` modulo `2^(m+1)` when the original count is even. -/
theorem modelCount_amplify_modEq (f : Formula) (m : ℕ) :
    (modelCount (amplify f m) : ℤ) ≡ parityResidue (modelCount f) [ZMOD (2 : ℤ) ^ (m + 1)] := by
  have h : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) _
  exact (modelCount_iterate_modEq f _).of_dvd (pow_dvd_pow _ h)

/-- The number of constructor nodes visited by a full traversal of the formula tree. -/
def nodeCount {n : ℕ} : BooleanFormula n → ℕ
  | .input _ | .const _ => 1
  | .and f g | .or f g => nodeCount f + nodeCount g + 1
  | .not f => nodeCount f + 1

private theorem nodeCount_le {n : ℕ} (f : BooleanFormula n) :
    nodeCount f ≤ 2 * f.size + 1 := by
  induction f <;> simp only [nodeCount, BooleanFormula.size] <;> omega

/-- Work of the disjoint-variable product: traverse both operands and write the new gate. -/
def multiplyWork (f g : Formula) : ℕ := nodeCount f.body + nodeCount g.body + 1

/-- A construction-work charge for a selector sum. It includes both operand traversals,
up to four operations per pinned variable (enumeration and guard nodes), and fixed overhead. -/
def addWork (f g : Formula) : ℕ :=
  nodeCount f.body + nodeCount g.body + 4 * (f.arity + g.arity) + 10

private theorem multiplyWork_le (f g : Formula) :
    multiplyWork f g ≤ 3 * (weight f + weight g) := by
  have hf := nodeCount_le f.body
  have hg := nodeCount_le g.body
  unfold multiplyWork weight
  omega

private theorem addWork_le (f g : Formula) : addWork f g ≤ 8 * (weight f + weight g) := by
  have hf := nodeCount_le f.body
  have hg := nodeCount_le g.body
  unfold addWork weight
  omega

private theorem weight_round (f : Formula) : weight (round f) ≤ 64 * weight f := by
  let s := multiply f f
  let c := multiply s f
  let q := multiply s s
  let l := multiply fourChoices c
  let r := multiply threeChoices q
  have hs : weight s ≤ 2 * weight f := by dsimp only [s]; simpa [two_mul] using weight_multiply f f
  have hc := weight_multiply s f
  have hq := weight_multiply s s
  have hl := weight_multiply fourChoices c
  have hr := weight_multiply threeChoices q
  have hsum := weight_add l r
  have h4 : weight fourChoices = 3 := rfl
  have h3 : weight threeChoices = 5 := rfl
  have hp : 1 ≤ weight f := by unfold weight; omega
  change weight c ≤ weight s + weight f at hc
  change weight q ≤ weight s + weight s at hq
  change weight l ≤ weight fourChoices + weight c at hl
  change weight r ≤ weight threeChoices + weight q at hr
  change weight (add l r) ≤ _
  omega

/-- Constructor work charged for all six operations used in one amplification round. -/
def roundWork (f : Formula) : ℕ :=
  let s := multiply f f
  let c := multiply s f
  let q := multiply s s
  multiplyWork f f + multiplyWork s f + multiplyWork s s + multiplyWork fourChoices c +
    multiplyWork threeChoices q + addWork (multiply fourChoices c) (multiply threeChoices q)

private theorem roundWork_le (f : Formula) : roundWork f ≤ 256 * weight f := by
  let s := multiply f f
  let c := multiply s f
  let q := multiply s s
  let l := multiply fourChoices c
  let r := multiply threeChoices q
  have hs : weight s ≤ weight f + weight f := weight_multiply f f
  have hc : weight c ≤ weight s + weight f := weight_multiply s f
  have hq : weight q ≤ weight s + weight s := weight_multiply s s
  have hl : weight l ≤ weight fourChoices + weight c := weight_multiply fourChoices c
  have hr : weight r ≤ weight threeChoices + weight q := weight_multiply threeChoices q
  have h4 : weight fourChoices = 3 := rfl
  have h3 : weight threeChoices = 5 := rfl
  have hp : 1 ≤ weight f := by unfold weight; omega
  have hff := multiplyWork_le f f
  have hsf := multiplyWork_le s f
  have hss := multiplyWork_le s s
  have hfc := multiplyWork_le fourChoices c
  have htq := multiplyWork_le threeChoices q
  have hlr := addWork_le l r
  change multiplyWork f f + multiplyWork s f + multiplyWork s s + multiplyWork fourChoices c +
    multiplyWork threeChoices q + addWork l r ≤ _
  omega

/-- Cumulative work of producing every intermediate formula in `r` rounds. The input is
provided with an explicit variable universe; the charge uses unit-cost constructor operations. -/
def constructionWork : ℕ → Formula → ℕ
  | 0, _ => 0
  | r + 1, f => constructionWork r f + roundWork (iterate r f)

private theorem weight_iterate_le (f : Formula) (r : ℕ) :
    weight (iterate r f) ≤ 64 ^ r * weight f := by
  induction r with
  | zero => simp [iterate]
  | succ r ih =>
    calc
      weight (iterate (r + 1) f) ≤ 64 * weight (iterate r f) := weight_round _
      _ ≤ 64 * (64 ^ r * weight f) := Nat.mul_le_mul_left _ ih
      _ = 64 ^ (r + 1) * weight f := by rw [pow_succ]; ac_rfl

private theorem constructionWork_le (f : Formula) (r : ℕ) :
    constructionWork r f ≤ 256 * (64 ^ r * weight f) := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have h := (roundWork_le (iterate r f)).trans
      (Nat.mul_le_mul_left 256 (weight_iterate_le f r))
    calc
      constructionWork (r + 1) f ≤ 2 * (256 * (64 ^ r * weight f)) := by
        rw [constructionWork, two_mul]
        exact Nat.add_le_add ih h
      _ ≤ 64 * (256 * (64 ^ r * weight f)) :=
        Nat.mul_le_mul_right _ (by decide : 2 ≤ 64)
      _ = 256 * (64 ^ (r + 1) * weight f) := by rw [pow_succ]; ac_rfl

private theorem roundMultiplier_le (m : ℕ) :
    64 ^ Nat.clog 2 (m + 1) ≤ (2 * (m + 1)) ^ 6 := by
  have hp : 2 ^ Nat.clog 2 (m + 1) ≤ 2 * (m + 1) := by
    by_cases hm : m = 0
    · simp [hm]
    have hpos := Nat.clog_pos (b := 2) (by decide) (show 1 < m + 1 by omega)
    have h := Nat.pow_pred_clog_lt_self 2 (show 1 < m + 1 by omega)
    calc
      2 ^ Nat.clog 2 (m + 1) = 2 ^ (Nat.clog 2 (m + 1)).pred * 2 := by
        nth_rw 1 [← Nat.succ_pred_eq_of_pos hpos]
        rw [pow_succ]
      _ ≤ 2 * (m + 1) := by omega
  calc
    64 ^ Nat.clog 2 (m + 1) = (2 ^ Nat.clog 2 (m + 1)) ^ 6 := by
      change (2 ^ 6 : ℕ) ^ Nat.clog 2 (m + 1) = _
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 6]
    _ ≤ _ := Nat.pow_le_pow_left hp 6

/-- The amplified output has weight at most `(2(m+1))^6` times the input weight. -/
theorem weight_amplify_le (f : Formula) (m : ℕ) :
    weight (amplify f m) ≤ (2 * (m + 1)) ^ 6 * weight f :=
  (weight_iterate_le f _).trans (Nat.mul_le_mul_right _ (roundMultiplier_le m))

/-- The total constructor work of amplification is polynomial in the unary parameter `m`
and the input weight, including every intermediate formula and every copied operand. -/
theorem constructionWork_amplify_le (f : Formula) (m : ℕ) :
    constructionWork (Nat.clog 2 (m + 1)) f ≤ 256 * ((2 * (m + 1)) ^ 6 * weight f) :=
  (constructionWork_le f _).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (roundMultiplier_le m)))

private theorem sum_modEq {R : Type*} {q : ℤ} (S : Finset R) (a b : R → ℤ)
    (h : ∀ r ∈ S, a r ≡ b r [ZMOD q]) :
    (∑ r ∈ S, a r) ≡ (∑ r ∈ S, b r) [ZMOD q] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr]
    exact (h r (Finset.mem_insert_self ..)).add
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- If there are at most `2^m` random strings, the sum of amplified assignment counts is
zero modulo `2^(m+1)` exactly when every original formula has an even model count. -/
theorem sum_amplified_modEq_zero_iff {R : Type*} [Fintype R] (m : ℕ) (f : R → Formula)
    (hm : Fintype.card R ≤ 2 ^ m) :
    ((∑ r, (modelCount (amplify (f r) m) : ℤ)) ≡ 0 [ZMOD (2 : ℤ) ^ (m + 1)]) ↔
      ∀ r, modelCount (f r) % 2 = 0 := by
  classical
  let S : Finset R := Finset.univ.filter fun r => modelCount (f r) % 2 = 1
  have hs : (∑ r, parityResidue (modelCount (f r))) = -(S.card : ℤ) := by
    rw [show S.card = ∑ r ∈ S, (1 : ℕ) from Finset.card_eq_sum_ones _]
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    simp only [Nat.cast_one]
    rw [show (∑ r ∈ S, (-1 : ℤ)) =
         ∑ r : R, if modelCount (f r) % 2 = 1 then -1 else 0 from Finset.sum_filter ..]
    rfl
  have h := sum_modEq Finset.univ (fun r => (modelCount (amplify (f r) m) : ℤ))
    (fun r => parityResidue (modelCount (f r))) fun r _ => modelCount_amplify_modEq (f r) m
  rw [hs] at h
  have hbound : S.card < (2 : ℕ) ^ (m + 1) := by
    have hc := (Finset.card_le_univ S).trans hm
    have hp : 0 < (2 : ℕ) ^ m := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega
  constructor
  · intro hz r
    have hd := (h.symm.trans hz).dvd
    have hc : (2 : ℕ) ^ (m + 1) ∣ S.card := by exact_mod_cast (show
      (2 : ℤ) ^ (m + 1) ∣ (S.card : ℤ) by simpa using hd)
    by_contra! hn
    have hodd : modelCount (f r) % 2 = 1 := by omega
    have hmem : r ∈ S := by simp [S, hodd]
    exact (Nat.not_le_of_lt hbound) (Nat.le_of_dvd (Finset.card_pos.2 ⟨r, hmem⟩) hc)
  · intro he
    have hS : S = ∅ := by ext r; simp [S, he r]
    simpa [hS] using h

end Cslib.Complexity.ParityModulusAmplification
