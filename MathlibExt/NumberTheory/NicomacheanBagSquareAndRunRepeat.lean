/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Nth
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.NumberTheory.NicomacheanTranslations
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bag-square second differences and run-and-repeat generating functions

This module establishes two asymptotic and enumerative results for the Nicomachean defect
`nicomacheanNu`:
- `nicomachean_bagSquare_root_secondDifference_tendsto`: the largest real translation root `ρ(m)`
  of the bag square `A_m^2` has second differences converging to `(3 + √105) / 12`, matching the
  closed-form quadratic root `t(m)`, while `s(m)` has second differences converging to
  `(3 - √105) / 12`.
- `nicomachean_run_repeat_generatingFunctions`: the ordered admissible pairs `(j_k, m_k)` for
  sequences `(1, …, j + 1, m, …, m)` with `2j` copies of `m` satisfy `ν = 0` everywhere and have
  rational generating functions with denominator `(1 - X)(1 - 6X + X^2)(1 + 6X + X^2)`.

## References

- Seon-Hong Kim and Kenneth B. Stolarsky, *Translations and Extensions of the Nicomachean Identity*,
  Journal of Integer Sequences 27 (2024), Article 24.6.3, Propositions 1 and 5.
-/

open Filter Topology PowerSeries

namespace MetaMathlibExt

/-! ### Part 1: Translated bag squares -/

private noncomputable def bagList (m : ℕ) : List ℝ :=
  (List.range' 1 m).flatMap fun i => (List.range' 1 m).map fun j => ((i * j : ℕ) : ℝ)

private noncomputable def bagT (m : ℕ) : ℝ :=
  (3 * ((m : ℝ) ^ 2 - 6 * m - 3) +
    Real.sqrt (3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11))) / 24

private noncomputable def bagS (m : ℕ) : ℝ :=
  (3 * ((m : ℝ) ^ 2 - 6 * m - 3) -
    Real.sqrt (3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11))) / 24

private theorem range'_one_sum (m : ℕ) :
    ((List.range' 1 m).map (fun i : ℕ => (i : ℝ))).sum = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton]
    push_cast
    ring

private theorem range'_one_sq_sum (m : ℕ) :
    ((List.range' 1 m).map (fun i : ℕ => (i : ℝ) ^ 2)).sum =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton]
    push_cast
    ring

private theorem range'_one_cube_sum (m : ℕ) :
    ((List.range' 1 m).map (fun i : ℕ => (i : ℝ) ^ 3)).sum =
      ((m : ℝ) * ((m : ℝ) + 1) / 2) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton]
    push_cast
    ring

private theorem length_flatMap_range' (l : List ℕ) (m : ℕ) :
    (l.flatMap fun i => (List.range' 1 m).map fun j => ((i * j : ℕ) : ℝ)).length =
      l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range',
      List.length_cons, ih]
    ring

private theorem bagList_length (m : ℕ) : (bagList m).length = m ^ 2 := by
  dsimp [bagList]
  rw [length_flatMap_range', List.length_range', sq]

private theorem sum_flatMap_range' (l : List ℕ) (m : ℕ) (g : ℝ → ℝ) (h : ℕ → ℝ)
    (hspec : ∀ i j : ℕ, g ((i * j : ℕ) : ℝ) = h i * h j) :
    ((l.flatMap fun i => (List.range' 1 m).map fun j => ((i * j : ℕ) : ℝ)).map g).sum =
      (l.map h).sum * ((List.range' 1 m).map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hrow : (((List.range' 1 m).map fun j => ((a * j : ℕ) : ℝ)).map g).sum =
        h a * ((List.range' 1 m).map h).sum := by
      have hmap : ((List.range' 1 m).map fun j => ((a * j : ℕ) : ℝ)).map g =
          (List.range' 1 m).map fun j => h a * h j := by
        rw [List.map_map]
        congr 1
        funext j
        exact hspec a j
      rw [hmap]
      exact List.sum_map_mul_left (List.range' 1 m) h (h a)
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, hrow]
    change h a * ((List.range' 1 m).map h).sum +
        (l.map h).sum * ((List.range' 1 m).map h).sum =
      (h a + (l.map h).sum) * ((List.range' 1 m).map h).sum
    ring

private theorem bagList_sum (m : ℕ) :
    (bagList m).sum = ((m : ℝ) * ((m : ℝ) + 1) / 2) ^ 2 := by
  have h := sum_flatMap_range' (List.range' 1 m) m id (fun i : ℕ => (i : ℝ))
    (fun i j => by push_cast; rfl)
  rw [List.map_id] at h
  dsimp [bagList]
  rw [h, range'_one_sum m, sq]

private theorem bagList_sq_sum (m : ℕ) :
    ((bagList m).map (· ^ 2)).sum =
      ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6) ^ 2 := by
  have h := sum_flatMap_range' (List.range' 1 m) m (· ^ 2) (fun i : ℕ => (i : ℝ) ^ 2)
    (fun i j => by push_cast; ring)
  dsimp [bagList]
  rw [h, range'_one_sq_sum m, sq]

private theorem bagList_cube_sum (m : ℕ) :
    ((bagList m).map (· ^ 3)).sum = ((m : ℝ) * ((m : ℝ) + 1) / 2) ^ 4 := by
  have h := sum_flatMap_range' (List.range' 1 m) m (· ^ 3) (fun i : ℕ => (i : ℝ) ^ 3)
    (fun i j => by push_cast; ring)
  dsimp [bagList]
  rw [h, range'_one_cube_sum m]
  ring

private theorem map_add_sum (σ : List ℝ) (x : ℝ) :
    (σ.map (· + x)).sum = σ.sum + (σ.length : ℝ) * x := by
  induction σ with
  | nil => simp
  | cons a σ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

private theorem map_add_cube_sum (σ : List ℝ) (x : ℝ) :
    ((σ.map (· + x)).map (· ^ 3)).sum =
      (σ.map (· ^ 3)).sum + 3 * (σ.map (· ^ 2)).sum * x +
        3 * σ.sum * x ^ 2 + (σ.length : ℝ) * x ^ 3 := by
  induction σ with
  | nil => simp
  | cons a σ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

private theorem nicomacheanNu_bagList_add (m : ℕ) (x : ℝ) :
    nicomacheanNu ((bagList m).map (· + x)) =
      -(m : ℝ) ^ 2 * x * (x - bagT m) * (x - bagS m) := by
  have hlen : ((bagList m).length : ℝ) = (m : ℝ) ^ 2 := by
    rw [bagList_length]
    push_cast
    ring
  have hpoly : nicomacheanNu ((bagList m).map (· + x)) =
      -(m : ℝ) ^ 2 * x * (x ^ 2 - ((m : ℝ) ^ 2 - 6 * (m : ℝ) - 3) / 4 * x +
        ((m : ℝ) + 1) ^ 2 * (-2 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1) / 12) := by
    rw [nicomacheanNu, map_add_sum, map_add_cube_sum, hlen, bagList_sum, bagList_sq_sum,
      bagList_cube_sum]
    ring
  let D : ℝ := 3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11)
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by positivity)
  have hquad : (x - bagT m) * (x - bagS m) =
      x ^ 2 - ((m : ℝ) ^ 2 - 6 * (m : ℝ) - 3) / 4 * x +
        ((m : ℝ) + 1) ^ 2 * (-2 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1) / 12 := by
    have hmul : (x - bagT m) * (x - bagS m) =
        x ^ 2 - ((m : ℝ) ^ 2 - 6 * (m : ℝ) - 3) / 4 * x +
          ((3 * ((m : ℝ) ^ 2 - 6 * m - 3)) ^ 2 - Real.sqrt D ^ 2) / 576 := by
      dsimp [bagT, bagS, D]
      ring
    rw [hmul, hsq]
    dsimp [D]
    ring
  rw [hpoly, ← hquad]
  ring

private theorem bagS_lt_zero_lt_bagT {m : ℕ} (hm : 3 ≤ m) :
    bagS m < 0 ∧ 0 < bagT m := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  let b : ℝ := 3 * ((m : ℝ) ^ 2 - 6 * m - 3)
  let D : ℝ := 3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11)
  have hdiff : D - b ^ 2 = 48 * ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) ^ 2 - 4 * m - 1) := by
    dsimp [D, b]
    ring
  have hquad_pos : 0 < 2 * (m : ℝ) ^ 2 - 4 * m - 1 := by linarith [sq_nonneg ((m : ℝ) - 3)]
  have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by positivity)
  have hb_sq_lt : b ^ 2 < Real.sqrt D ^ 2 := by
    rw [hsqrt_sq]
    have hmul_pos : 0 < 48 * ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) ^ 2 - 4 * m - 1) := by positivity
    linarith [hdiff]
  have hsqrt_nn : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hS : bagS m < 0 := by
    dsimp [bagS]
    change (b - Real.sqrt D) / 24 < 0
    by_contra hle
    have hnn : 0 ≤ b - Real.sqrt D := by linarith
    have hprod : 0 ≤ (b - Real.sqrt D) * (b + Real.sqrt D) := mul_nonneg hnn (by linarith)
    have hid : (b - Real.sqrt D) * (b + Real.sqrt D) = b ^ 2 - Real.sqrt D ^ 2 := by ring
    linarith
  have hT : 0 < bagT m := by
    dsimp [bagT]
    change 0 < (b + Real.sqrt D) / 24
    by_contra hle
    have hnp : 0 ≤ -b - Real.sqrt D := by linarith
    have hprod : 0 ≤ (-b - Real.sqrt D) * (-b + Real.sqrt D) := mul_nonneg hnp (by linarith)
    have hid : (-b - Real.sqrt D) * (-b + Real.sqrt D) = b ^ 2 - Real.sqrt D ^ 2 := by ring
    linarith
  exact ⟨hS, hT⟩

private theorem bagRoot_sSup_eq {m : ℕ} (hm : 3 ≤ m) :
    sSup {x : ℝ | nicomacheanNu ((bagList m).map (· + x)) = 0} = bagT m := by
  obtain ⟨hS, hT⟩ := bagS_lt_zero_lt_bagT hm
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · change nicomacheanNu ((bagList m).map (· + bagT m)) = 0
    rw [nicomacheanNu_bagList_add]
    ring
  · intro x hx
    change nicomacheanNu ((bagList m).map (· + x)) = 0 at hx
    rw [nicomacheanNu_bagList_add] at hx
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_ne : -(m : ℝ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hm_pos.ne')
    rcases mul_eq_zero.mp hx with h1 | hxS
    · rcases mul_eq_zero.mp h1 with hm0 | hxT
      · rcases mul_eq_zero.mp hm0 with hbad | rfl
        · exact (hm_ne hbad).elim
        · exact hT.le
      · rw [sub_eq_zero.mp hxT]
    · rw [sub_eq_zero.mp hxS]
      linarith

private theorem sqrt_factor_secondDifference_tendsto :
    let f : ℕ → ℝ := fun m =>
      Real.sqrt (3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11))
    Tendsto (fun m => f (m + 2) - 2 * f (m + 1) + f m) atTop (𝓝 (2 * Real.sqrt 105)) := by
  intro f
  let a : ℝ := Real.sqrt 105
  let b : ℝ := 51 / a
  let c : ℝ := 33 - b ^ 2
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have ha_sq : a ^ 2 = 105 := Real.sq_sqrt (by norm_num)
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let g : ℕ → ℝ := fun m =>
    (1 - (m : ℝ)⁻¹) /
      (Real.sqrt (105 + 102 * (m : ℝ)⁻¹ + 33 * (m : ℝ)⁻¹ ^ 2) + (a + b * (m : ℝ)⁻¹))
  have hnum : Tendsto (fun m : ℕ => (1 : ℝ) - (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hinv :
      Tendsto (fun m : ℕ => (1 : ℝ) - (m : ℝ)⁻¹) atTop (𝓝 (1 - 0)))
  have hin : Tendsto (fun m : ℕ => (105 : ℝ) + 102 * (m : ℝ)⁻¹ + 33 * (m : ℝ)⁻¹ ^ 2) atTop
      (𝓝 (105 + 102 * 0 + 33 * 0 ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
      (tendsto_const_nhds.mul (hinv.pow 2))
  have hden : Tendsto
      (fun m : ℕ => Real.sqrt (105 + 102 * (m : ℝ)⁻¹ + 33 * (m : ℝ)⁻¹ ^ 2) + (a + b * (m : ℝ)⁻¹))
      atTop (𝓝 (2 * a)) := by
    have hsum := hin.sqrt.add
      ((tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := b)).mul hinv))
    simpa [a, two_mul] using hsum
  have hg : Tendsto (fun m : ℕ => c * g m) atTop (𝓝 (c * (1 / (2 * a)))) :=
    tendsto_const_nhds.mul (hnum.div hden (by positivity))
  let L : ℕ → ℝ := fun m => ((m : ℝ) - 1) * (a * m + b)
  have hev : (fun m : ℕ => c * g m) =ᶠ[atTop] (fun m : ℕ => f m - L m) := by
    refine eventually_atTop.2 ⟨1, fun m hm => ?_⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hm1 : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
    let S : ℝ := Real.sqrt (105 + 102 * (m : ℝ)⁻¹ + 33 * (m : ℝ)⁻¹ ^ 2)
    have hf_eq : f m = ((m : ℝ) - 1) * ((m : ℝ) * S) := by
      have h1 : 3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11) =
          ((m : ℝ) - 1) ^ 2 * (105 * (m : ℝ) ^ 2 + 102 * m + 33) := by ring
      have h2 : 105 * (m : ℝ) ^ 2 + 102 * m + 33 =
          (m : ℝ) ^ 2 * (105 + 102 * (m : ℝ)⁻¹ + 33 * (m : ℝ)⁻¹ ^ 2) := by
        field_simp
      change Real.sqrt (3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11)) = _
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm1, h2,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm_pos.le]
    have hS_sq : S ^ 2 = 105 + 102 * (m : ℝ)⁻¹ + 33 * (m : ℝ)⁻¹ ^ 2 := by
      dsimp [S]
      exact Real.sq_sqrt (by positivity)
    have hden_pos : 0 < S + (a + b * (m : ℝ)⁻¹) := by positivity
    have hdiff_sq : S ^ 2 - (a + b * (m : ℝ)⁻¹) ^ 2 = c * (m : ℝ)⁻¹ ^ 2 := by
      rw [hS_sq]
      dsimp [c, b]
      field_simp
      rw [ha_sq]
      ring
    have hdiff_eq : (m : ℝ) * (S - (a + b * (m : ℝ)⁻¹)) = (m : ℝ) * S - (a * m + b) := by
      field_simp
    change c * ((1 - (m : ℝ)⁻¹) / (S + (a + b * (m : ℝ)⁻¹))) = f m - L m
    rw [hf_eq]
    dsimp [L]
    rw [← mul_sub, ← hdiff_eq, ← mul_assoc, ← mul_div_assoc, div_eq_iff hden_pos.ne']
    have hkey : ((m : ℝ) - 1) * (m : ℝ) * (S - (a + b * (m : ℝ)⁻¹)) * (S + (a + b * (m : ℝ)⁻¹)) =
        ((m : ℝ) - 1) * (m : ℝ) * (c * (m : ℝ)⁻¹ ^ 2) := by
      linear_combination ((m : ℝ) - 1) * (m : ℝ) * hdiff_sq
    rw [hkey]
    field_simp
  have hrem : Tendsto (fun m : ℕ => f m - L m) atTop (𝓝 (c * (1 / (2 * a)))) := hg.congr' hev
  have hrem1 : Tendsto (fun m : ℕ => f (m + 1) - L (m + 1)) atTop (𝓝 (c * (1 / (2 * a)))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hrem
  have hrem2 : Tendsto (fun m : ℕ => f (m + 2) - L (m + 2)) atTop (𝓝 (c * (1 / (2 * a)))) :=
    (tendsto_add_atTop_iff_nat 2).mpr hrem
  have hrem_diff :
      Tendsto (fun m : ℕ => (f (m + 2) - L (m + 2)) - 2 * (f (m + 1) - L (m + 1)) +
        (f m - L m)) atTop (𝓝 0) := by
    have h0 := (hrem2.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hrem1)).add hrem
    have hzero : c * (1 / (2 * a)) - 2 * (c * (1 / (2 * a))) + c * (1 / (2 * a)) = 0 := by ring
    rwa [hzero] at h0
  have hL_diff : ∀ m : ℕ, L (m + 2) - 2 * L (m + 1) + L m = 2 * a := by
    intro m
    dsimp [L]
    push_cast
    ring
  have htot := (tendsto_const_nhds (x := 2 * a)).add hrem_diff
  have hcongr : (fun m : ℕ => 2 * a + ((f (m + 2) - L (m + 2)) - 2 * (f (m + 1) - L (m + 1)) +
      (f m - L m))) = fun m => f (m + 2) - 2 * f (m + 1) + f m := by
    funext m
    linarith [hL_diff m]
  rw [hcongr, add_zero] at htot
  exact htot

/-! ### Part 2: Run-and-repeat Nicomachean sequences -/

private def runRepeat (j : ℕ) (m : ℤ) : List ℤ :=
  (List.range' 1 (j + 1)).map (fun i : ℕ => (i : ℤ)) ++ List.replicate (2 * j) m

private theorem range'_one_int_sum_mul_two (n : ℕ) :
    2 * ((List.range' 1 n).map (fun i : ℕ => (i : ℤ))).sum = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, mul_add, ih]
    push_cast
    ring

private theorem range'_one_int_cube_sum_mul_four (n : ℕ) :
    4 * (((List.range' 1 n).map (fun i : ℕ => (i : ℤ))).map (· ^ 3)).sum =
      ((n : ℤ) * ((n : ℤ) + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, List.map_append, List.sum_append, List.map_singleton,
      List.map_singleton, List.sum_singleton, mul_add, ih]
    push_cast
    ring

private theorem nicomacheanNu_range'_one_int (n : ℕ) :
    nicomacheanNu ((List.range' 1 n).map (fun i : ℕ => (i : ℤ))) = 0 := by
  have h4 : 4 * nicomacheanNu ((List.range' 1 n).map (fun i : ℕ => (i : ℤ))) = 0 := by
    rw [nicomacheanNu, mul_sub]
    have hs := range'_one_int_sum_mul_two n
    have hc := range'_one_int_cube_sum_mul_four n
    linear_combination (2 * ((List.range' 1 n).map (fun i : ℕ => (i : ℤ))).sum +
      (n : ℤ) * ((n : ℤ) + 1)) * hs - hc
  linarith

private theorem nicomacheanNu_runRepeat (j : ℕ) (m : ℤ) :
    nicomacheanNu (runRepeat j m) =
      -2 * (j : ℤ) * m * ((m - (j : ℤ)) ^ 2 - (2 * (j : ℤ) ^ 2 + 3 * (j : ℤ) + 2)) := by
  rw [runRepeat, nicomacheanNu_append, nicomacheanNu_range'_one_int]
  simp only [List.sum_replicate, List.map_replicate, nsmul_eq_mul]
  have hs := range'_one_int_sum_mul_two (j + 1)
  push_cast at hs ⊢
  linear_combination (2 * (j : ℤ) * m) * hs

private theorem nat_sqrt_sq (d : ℕ) : Nat.sqrt (d ^ 2) = d := by
  have h1 : Nat.sqrt (d ^ 2) * Nat.sqrt (d ^ 2) ≤ d ^ 2 := Nat.sqrt_le (d ^ 2)
  have h2 : d ^ 2 < (Nat.sqrt (d ^ 2) + 1) * (Nat.sqrt (d ^ 2) + 1) := Nat.lt_succ_sqrt (d ^ 2)
  have hle : Nat.sqrt (d ^ 2) ≤ d := by nlinarith
  have hlt : d < Nat.sqrt (d ^ 2) + 1 := by nlinarith
  omega

private theorem runRepeat_admissible_iff (j : ℕ) :
    (0 < j ∧ ∃ m : ℤ, 0 < m ∧ nicomacheanNu (runRepeat j m) = 0) ↔
      0 < j ∧ ∃ d : ℕ, 2 * j ^ 2 + 3 * j + 2 = d ^ 2 := by
  constructor
  · rintro ⟨hj, m, hm, hnu⟩
    refine ⟨hj, (m - (j : ℤ)).natAbs, ?_⟩
    rw [nicomacheanNu_runRepeat] at hnu
    have hcoeff : -2 * (j : ℤ) * m ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (by positivity)
    have hsub : (m - (j : ℤ)) ^ 2 - (2 * (j : ℤ) ^ 2 + 3 * (j : ℤ) + 2) = 0 :=
      (mul_eq_zero.mp hnu).resolve_left hcoeff
    have hsq : ((m - (j : ℤ)).natAbs : ℤ) ^ 2 = (m - (j : ℤ)) ^ 2 := by
      simp only [sq, Int.natAbs_mul_self']
    have hZ : 2 * (j : ℤ) ^ 2 + 3 * (j : ℤ) + 2 = ((m - (j : ℤ)).natAbs : ℤ) ^ 2 := by
      rw [hsq]
      linarith
    exact_mod_cast hZ
  · rintro ⟨hj, d, hd⟩
    refine ⟨hj, (j + d : ℤ), by positivity, ?_⟩
    rw [nicomacheanNu_runRepeat]
    have hdZ : (d : ℤ) ^ 2 = 2 * (j : ℤ) ^ 2 + 3 * (j : ℤ) + 2 := by exact_mod_cast hd.symm
    have hzero : (((j + d : ℤ) - (j : ℤ)) ^ 2 - (2 * (j : ℤ) ^ 2 + 3 * (j : ℤ) + 2)) = 0 := by
      linear_combination hdZ
    rw [hzero, mul_zero]

private def pairA : ℕ → ℤ × ℤ
  | 0 => (11, 8)
  | n + 1 => let p := pairA n; (17 * p.1 + 24 * p.2, 12 * p.1 + 17 * p.2)

private def pairB : ℕ → ℤ × ℤ
  | 0 => (31, 22)
  | n + 1 => let p := pairB n; (17 * p.1 + 24 * p.2, 12 * p.1 + 17 * p.2)

private theorem pairA_props (n : ℕ) :
    (pairA n).1 ^ 2 - 2 * (pairA n).2 ^ 2 = -7 ∧
      (pairA n).1 % 4 = 3 ∧ (pairA n).2 % 2 = 0 ∧ 0 < (pairA n).1 ∧ 0 < (pairA n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨hpell, hu, hv, hup, hvp⟩
    dsimp [pairA]
    refine ⟨by linear_combination hpell, by omega, by omega, by omega, by omega⟩

private theorem pairB_props (n : ℕ) :
    (pairB n).1 ^ 2 - 2 * (pairB n).2 ^ 2 = -7 ∧
      (pairB n).1 % 4 = 3 ∧ (pairB n).2 % 2 = 0 ∧ 0 < (pairB n).1 ∧ 0 < (pairB n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨hpell, hu, hv, hup, hvp⟩
    dsimp [pairB]
    refine ⟨by linear_combination hpell, by omega, by omega, by omega, by omega⟩

private theorem pairA_pairB_interleave (n : ℕ) :
    (pairA n).1 < (pairB n).1 ∧ (pairA n).2 < (pairB n).2 ∧
      (pairB n).1 < (pairA (n + 1)).1 ∧ (pairB n).2 < (pairA (n + 1)).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    dsimp [pairA, pairB] at h1 h2 h3 h4 ⊢
    omega

private theorem pairA_rec (n : ℕ) :
    (pairA (n + 2)).1 - 34 * (pairA (n + 1)).1 + (pairA n).1 = 0 ∧
      (pairA (n + 2)).2 - 34 * (pairA (n + 1)).2 + (pairA n).2 = 0 := by
  dsimp [pairA]
  constructor <;> ring

private theorem pairB_rec (n : ℕ) :
    (pairB (n + 2)).1 - 34 * (pairB (n + 1)).1 + (pairB n).1 = 0 ∧
      (pairB (n + 2)).2 - 34 * (pairB (n + 1)).2 + (pairB n).2 = 0 := by
  dsimp [pairB]
  constructor <;> ring

private def uvSeq (k : ℕ) : ℤ × ℤ :=
  if k % 2 = 0 then pairA (k / 2) else pairB (k / 2)

private theorem uvSeq_even (n : ℕ) : uvSeq (2 * n) = pairA n := by
  simp [uvSeq]

private theorem uvSeq_odd (n : ℕ) : uvSeq (2 * n + 1) = pairB n := by
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [uvSeq, hmod, hdiv]

private theorem uvSeq_props (k : ℕ) :
    (uvSeq k).1 ^ 2 - 2 * (uvSeq k).2 ^ 2 = -7 ∧
      (uvSeq k).1 % 4 = 3 ∧ (uvSeq k).2 % 2 = 0 ∧ 11 ≤ (uvSeq k).1 ∧ 8 ≤ (uvSeq k).2 := by
  have h01 : ∀ n, 11 ≤ (pairA n).1 ∧ 8 ≤ (pairA n).2 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => dsimp [pairA]; omega
  have h02 : ∀ n, 11 ≤ (pairB n).1 ∧ 8 ≤ (pairB n).2 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => dsimp [pairB]; omega
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [uvSeq_even]
    rcases pairA_props n with ⟨hp, hu, hv, _, _⟩
    rcases h01 n with ⟨ha1, ha2⟩
    exact ⟨hp, hu, hv, ha1, ha2⟩
  · rw [uvSeq_odd]
    rcases pairB_props n with ⟨hp, hu, hv, _, _⟩
    rcases h02 n with ⟨hb1, hb2⟩
    exact ⟨hp, hu, hv, hb1, hb2⟩

private theorem uvSeq_strictMono : StrictMono (fun k => (uvSeq k).1) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [uvSeq_even, uvSeq_odd]
    exact (pairA_pairB_interleave n).1
  · have heq : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [heq, uvSeq_odd, uvSeq_even]
    exact (pairA_pairB_interleave n).2.2.1

private theorem uvSeq_rec (k : ℕ) :
    (uvSeq (k + 4)).1 - 34 * (uvSeq (k + 2)).1 + (uvSeq k).1 = 0 ∧
      (uvSeq (k + 4)).2 - 34 * (uvSeq (k + 2)).2 + (uvSeq k).2 = 0 := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have h2 : 2 * n + 2 = 2 * (n + 1) := by omega
    have h4 : 2 * n + 4 = 2 * (n + 2) := by omega
    rw [h2, h4, uvSeq_even, uvSeq_even, uvSeq_even]
    exact pairA_rec n
  · have h2 : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by omega
    have h4 : 2 * n + 1 + 4 = 2 * (n + 2) + 1 := by omega
    rw [h2, h4, uvSeq_odd, uvSeq_odd, uvSeq_odd]
    exact pairB_rec n

private def jSeq (k : ℕ) : ℕ := (((uvSeq k).1 - 3) / 4).toNat

private def dSeq (k : ℕ) : ℕ := ((uvSeq k).2 / 2).toNat

private theorem jSeq_dSeq_spec (k : ℕ) :
    4 * (jSeq k : ℤ) + 3 = (uvSeq k).1 ∧ 2 * (dSeq k : ℤ) = (uvSeq k).2 ∧
      0 < jSeq k ∧ 2 * jSeq k ^ 2 + 3 * jSeq k + 2 = dSeq k ^ 2 := by
  rcases uvSeq_props k with ⟨hpell, hu, hv, hu11, hv8⟩
  have hjZ : 4 * (jSeq k : ℤ) + 3 = (uvSeq k).1 := by
    dsimp [jSeq]
    omega
  have hdZ : 2 * (dSeq k : ℤ) = (uvSeq k).2 := by
    dsimp [dSeq]
    omega
  have hjpos : 0 < jSeq k := by omega
  have hid : 8 * (2 * (jSeq k : ℤ) ^ 2 + 3 * (jSeq k : ℤ) + 2 - (dSeq k : ℤ) ^ 2) =
      (4 * (jSeq k : ℤ) + 3) ^ 2 - 2 * (2 * (dSeq k : ℤ)) ^ 2 + 7 := by ring
  rw [hjZ, hdZ, hpell] at hid
  have hsqZ : 2 * (jSeq k : ℤ) ^ 2 + 3 * (jSeq k : ℤ) + 2 = (dSeq k : ℤ) ^ 2 := by linarith
  have hsq : 2 * jSeq k ^ 2 + 3 * jSeq k + 2 = dSeq k ^ 2 := by exact_mod_cast hsqZ
  exact ⟨hjZ, hdZ, hjpos, hsq⟩

private theorem jSeq_strictMono : StrictMono jSeq := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := (jSeq_dSeq_spec k).1
  have h2 := (jSeq_dSeq_spec (k + 1)).1
  have hlt : (uvSeq k).1 < (uvSeq (k + 1)).1 := uvSeq_strictMono (Nat.lt_succ_self k)
  have hltZ : (jSeq k : ℤ) < (jSeq (k + 1) : ℤ) := by omega
  exact_mod_cast hltZ

private def iterT : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | n + 1, p => let q := iterT n p; (3 * q.1 + 4 * q.2, 2 * q.1 + 3 * q.2)

private theorem iterT_even_mod_four (n : ℕ) (p : ℤ × ℤ) (hp : p.1 % 4 = 1) :
    (iterT (2 * n) p).1 % 4 = 1 := by
  induction n with
  | zero => simpa [iterT] using hp
  | succ n ih =>
    have heq : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [heq]
    dsimp [iterT]
    omega

private theorem iterT_odd_one_two (n : ℕ) : iterT (2 * n + 1) (1, 2) = pairA n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have heq : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    rw [heq]
    change (let q := (let r := iterT (2 * n + 1) (1, 2); (3 * r.1 + 4 * r.2, 2 * r.1 + 3 * r.2));
      (3 * q.1 + 4 * q.2, 2 * q.1 + 3 * q.2)) = pairA (n + 1)
    rw [ih]
    dsimp [pairA]
    ext <;> ring

private theorem iterT_odd_five_four (n : ℕ) : iterT (2 * n + 1) (5, 4) = pairB n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have heq : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    rw [heq]
    change (let q := (let r := iterT (2 * n + 1) (5, 4); (3 * r.1 + 4 * r.2, 2 * r.1 + 3 * r.2));
      (3 * q.1 + 4 * q.2, 2 * q.1 + 3 * q.2)) = pairB (n + 1)
    rw [ih]
    dsimp [pairB]
    ext <;> ring

private theorem pell_neg_seven_descent : ∀ V : ℕ, 0 < V → ∀ u : ℤ, 0 < u →
    u ^ 2 - 2 * (V : ℤ) ^ 2 = -7 →
    ∃ n : ℕ, (u, (V : ℤ)) = iterT n (1, 2) ∨ (u, (V : ℤ)) = iterT n (5, 4) := by
  intro V
  refine Nat.strong_induction_on V ?_
  intro V ih hV u hu hpell
  by_cases hV5 : V ≤ 5
  · have hVcases : V = 1 ∨ V = 2 ∨ V = 3 ∨ V = 4 ∨ V = 5 := by omega
    rcases hVcases with rfl | rfl | rfl | rfl | rfl
    · norm_num at hpell
      exfalso; linarith [sq_nonneg u]
    · norm_num at hpell
      have hfac : (u - 1) * (u + 1) = 0 := by linear_combination hpell
      rcases mul_eq_zero.mp hfac with h | h
      · refine ⟨0, Or.inl ?_⟩
        have hu1 : u = 1 := by linarith
        rw [hu1]; rfl
      · exfalso; linarith
    · norm_num at hpell
      exfalso
      have : u ≤ 3 ∨ 4 ≤ u := by omega
      rcases this with h | h <;> nlinarith
    · norm_num at hpell
      have hfac : (u - 5) * (u + 5) = 0 := by linear_combination hpell
      rcases mul_eq_zero.mp hfac with h | h
      · refine ⟨0, Or.inr ?_⟩
        have hu5 : u = 5 := by linarith
        rw [hu5]; rfl
      · exfalso; linarith
    · norm_num at hpell
      exfalso
      have : u ≤ 6 ∨ 7 ≤ u := by omega
      rcases this with h | h <;> nlinarith
  · have hV6 : (6 : ℤ) ≤ V := by omega
    let u' : ℤ := 3 * u - 4 * (V : ℤ)
    let v' : ℤ := 3 * (V : ℤ) - 2 * u
    have hpell' : u' ^ 2 - 2 * v' ^ 2 = -7 := by
      dsimp [u', v']
      linear_combination hpell
    have hu' : 0 < u' := by
      have hsq : 16 * (V : ℤ) ^ 2 < 9 * u ^ 2 := by nlinarith
      nlinarith
    have hv' : 0 < v' := by
      have hsq : 4 * u ^ 2 < 9 * (V : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hv_lt_u : (V : ℤ) < u := by nlinarith
    have hv'_lt : v' < (V : ℤ) := by dsimp [v']; linarith
    let V' : ℕ := v'.toNat
    have hV'_eq : (V' : ℤ) = v' := Int.toNat_of_nonneg hv'.le
    have hV'_pos : 0 < V' := by omega
    have hV'_lt : V' < V := by omega
    have hpell'' : u' ^ 2 - 2 * (V' : ℤ) ^ 2 = -7 := by rw [hV'_eq]; exact hpell'
    obtain ⟨n, hn⟩ := ih V' hV'_lt hV'_pos u' hu' hpell''
    have hstep : (u, (V : ℤ)) = (3 * u' + 4 * (V' : ℤ), 2 * u' + 3 * (V' : ℤ)) := by
      rw [hV'_eq]
      ext <;> dsimp [u', v'] <;> ring
    refine ⟨n + 1, ?_⟩
    rcases hn with hn | hn
    · left
      rw [hstep]
      dsimp [iterT]
      rw [← hn]
    · right
      rw [hstep]
      dsimp [iterT]
      rw [← hn]

private theorem jSeq_surj {j : ℕ} (hj : 0 < j) (d : ℕ) (hd : 2 * j ^ 2 + 3 * j + 2 = d ^ 2) :
    ∃ k : ℕ, jSeq k = j := by
  let u : ℤ := 4 * (j : ℤ) + 3
  let V : ℕ := 2 * d
  have hV_pos : 0 < V := by
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0] at hd
      omega
    omega
  have hu_pos : 0 < u := by dsimp [u]; omega
  have hpell : u ^ 2 - 2 * (V : ℤ) ^ 2 = -7 := by
    have hdZ : (d : ℤ) ^ 2 = 2 * (j : ℤ) ^ 2 + 3 * (j : ℤ) + 2 := by exact_mod_cast hd.symm
    have hV_cast : (V : ℤ) = 2 * (d : ℤ) := by exact_mod_cast (rfl : V = 2 * d)
    dsimp [u]
    rw [hV_cast]
    linear_combination -8 * hdZ
  obtain ⟨n, hn⟩ := pell_neg_seven_descent V hV_pos u hu_pos hpell
  have hu_mod : u % 4 = 3 := by dsimp [u]; omega
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exfalso
    rcases hn with hn | hn
    · have h1 := congrArg (fun p : ℤ × ℤ => p.1 % 4) hn
      have hmod := iterT_even_mod_four m (1, 2) rfl
      omega
    · have h1 := congrArg (fun p : ℤ × ℤ => p.1 % 4) hn
      have hmod := iterT_even_mod_four m (5, 4) rfl
      omega
  · rcases hn with hn | hn
    · rw [iterT_odd_one_two] at hn
      refine ⟨2 * m, ?_⟩
      have hj1 := (jSeq_dSeq_spec (2 * m)).1
      rw [uvSeq_even] at hj1
      have h1 := congrArg Prod.fst hn
      dsimp [u] at h1
      omega
    · rw [iterT_odd_five_four] at hn
      refine ⟨2 * m + 1, ?_⟩
      have hj1 := (jSeq_dSeq_spec (2 * m + 1)).1
      rw [uvSeq_odd] at hj1
      have h1 := congrArg Prod.fst hn
      dsimp [u] at h1
      omega

private theorem generatingFunction_j_aux (f : ℕ → ℤ)
    (h0 : f 0 = 2) (h1 : f 1 = 7) (h2 : f 2 = 94) (h3 : f 3 = 263)
    (hrec : ∀ k, f (k + 4) - 34 * f (k + 2) + f k = 24) :
    (X - 1) * (1 - 6 * X + X ^ 2) * (1 + 6 * X + X ^ 2) * PowerSeries.mk f =
      X ^ 4 + X ^ 3 - 19 * X ^ 2 - 5 * X - 2 := by
  let F : ℤ⟦X⟧ := PowerSeries.mk f
  have hlhs : (X - 1) * (1 - 6 * X + X ^ 2) * (1 + 6 * X + X ^ 2) * F =
      -F + X ^ 1 * F + 34 * (X ^ 2 * F) - 34 * (X ^ 3 * F) - X ^ 4 * F + X ^ 5 * F := by
    ring
  have hrhs : (X ^ 4 + X ^ 3 - 19 * X ^ 2 - 5 * X - 2 : ℤ⟦X⟧) =
      X ^ 4 + X ^ 3 - 19 * X ^ 2 - 5 * X - 2 * 1 := by
    ring
  rw [hlhs, hrhs]
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | _ | _ | _ | _ | k
  · simp only [F, map_add, map_sub, map_neg, coeff_ofNat_mul, coeff_X_pow_mul',
      coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    rw [h0]
  · simp only [F, map_add, map_sub, map_neg, coeff_ofNat_mul, coeff_X_pow_mul',
      coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    rw [h0, h1]
    norm_num
  · simp only [F, map_add, map_sub, map_neg, coeff_ofNat_mul, coeff_X_pow_mul',
      coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    rw [h0, h1, h2]
    norm_num
  · simp only [F, map_add, map_sub, map_neg, coeff_ofNat_mul, coeff_X_pow_mul',
      coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    rw [h0, h1, h2, h3]
    norm_num
  · have hf4 := hrec 0
    rw [h0, h2] at hf4
    simp only [F, map_add, map_sub, map_neg, coeff_ofNat_mul, coeff_X_pow_mul',
      coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    rw [h0, h1, h2, h3]
    linarith
  · have h1m : 1 ≤ k + 5 := by omega
    have h2m : 2 ≤ k + 5 := by omega
    have h3m : 3 ≤ k + 5 := by omega
    have h4m : 4 ≤ k + 5 := by omega
    have h5m : 5 ≤ k + 5 := by omega
    have hs1 : k + 5 - 1 = k + 4 := by omega
    have hs2 : k + 5 - 2 = k + 3 := by omega
    have hs3 : k + 5 - 3 = k + 2 := by omega
    have hs4 : k + 5 - 4 = k + 1 := by omega
    have hs5 : k + 5 - 5 = k := by omega
    have hne0 : k + 5 ≠ 0 := by omega
    have hne1 : k + 5 ≠ 1 := by omega
    have hne2 : k + 5 ≠ 2 := by omega
    have hne3 : k + 5 ≠ 3 := by omega
    have hne4 : k + 5 ≠ 4 := by omega
    simp only [F, map_add, map_sub, map_neg, coeff_ofNat_mul, coeff_X_pow_mul',
      h1m, h2m, h3m, h4m, h5m, ite_true, hs1, hs2, hs3, hs4, hs5, coeff_mk,
      coeff_X_pow, coeff_X, coeff_one, hne0, hne1, hne2, hne3, hne4, ite_false,
      mul_zero, add_zero, sub_zero]
    linear_combination hrec k - hrec (k + 1)

private theorem generatingFunction_m_aux (f : ℕ → ℤ)
    (h0 : f 0 = 6) (h1 : f 1 = 18) (h2 : f 2 = 228) (h3 : f 3 = 636)
    (hrec : ∀ k, f (k + 4) - 34 * f (k + 2) + f k = 24) :
    (1 - X) * (1 - 6 * X + X ^ 2) * (1 + 6 * X + X ^ 2) * PowerSeries.mk f =
      6 * (1 + X) ^ 2 := by
  let F : ℤ⟦X⟧ := PowerSeries.mk f
  have hlhs : (1 - X) * (1 - 6 * X + X ^ 2) * (1 + 6 * X + X ^ 2) * F =
      F - X ^ 1 * F - 34 * (X ^ 2 * F) + 34 * (X ^ 3 * F) + X ^ 4 * F - X ^ 5 * F := by
    ring
  have hrhs : (6 * (1 + X) ^ 2 : ℤ⟦X⟧) = 6 * 1 + 12 * X + 6 * X ^ 2 := by
    ring
  rw [hlhs, hrhs]
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | _ | _ | _ | _ | k
  · simp only [F, map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul',
      coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    rw [h0]
  · simp only [F, map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul',
      coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    rw [h0, h1]
    norm_num
  · simp only [F, map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul',
      coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    rw [h0, h1, h2]
    norm_num
  · simp only [F, map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul',
      coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    rw [h0, h1, h2, h3]
    norm_num
  · have hf4 := hrec 0
    rw [h0, h2] at hf4
    simp only [F, map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul',
      coeff_mk, coeff_X_pow, coeff_X, coeff_one]
    norm_num
    rw [h0, h1, h2, h3]
    linarith
  · have h1m : 1 ≤ k + 5 := by omega
    have h2m : 2 ≤ k + 5 := by omega
    have h3m : 3 ≤ k + 5 := by omega
    have h4m : 4 ≤ k + 5 := by omega
    have h5m : 5 ≤ k + 5 := by omega
    have hs1 : k + 5 - 1 = k + 4 := by omega
    have hs2 : k + 5 - 2 = k + 3 := by omega
    have hs3 : k + 5 - 3 = k + 2 := by omega
    have hs4 : k + 5 - 4 = k + 1 := by omega
    have hs5 : k + 5 - 5 = k := by omega
    have hne0 : k + 5 ≠ 0 := by omega
    have hne1 : k + 5 ≠ 1 := by omega
    have hne2 : k + 5 ≠ 2 := by omega
    simp only [F, map_add, map_sub, coeff_ofNat_mul, coeff_X_pow_mul',
      h1m, h2m, h3m, h4m, h5m, ite_true, hs1, hs2, hs3, hs4, hs5, coeff_mk, coeff_X_pow,
      coeff_X, coeff_one, hne0, hne1, hne2, ite_false, mul_zero, add_zero]
    linear_combination hrec (k + 1) - hrec k

@[expose] public section

/-- **Second differences of roots of translated Nicomachean bag squares.** Write
$\nu(a_1, \dots, a_k) = (a_1 + \dots + a_k)^2 - (a_1^3 + \dots + a_k^3)$ for the Nicomachean defect
of a finite sequence. For natural numbers $m$ let

$$t(m) = \frac{3(m^2 - 6m - 3) + \sqrt{3(m-1)^2(35m^2 + 34m + 11)}}{24},$$

$$s(m) = \frac{3(m^2 - 6m - 3) - \sqrt{3(m-1)^2(35m^2 + 34m + 11)}}{24},$$

let $A_m^2$ be the sequence of the $m^2$ products $ij$ with $1 \le i, j \le m$ (the bag square of
$(1, 2, \dots, m)$), let $A_m^2 + x$ be the sequence obtained by adding $x$ to every entry, and let
$\rho(m)$ be the supremum of the set of real $x$ with $\nu(A_m^2 + x) = 0$. Then, as $m \to \infty$,
the second differences $t(m+2) - 2t(m+1) + t(m)$ and $\rho(m+2) - 2\rho(m+1) + \rho(m)$ converge
to $(3 + \sqrt{105})/12$, and $s(m+2) - 2s(m+1) + s(m)$ converges to $(3 - \sqrt{105})/12$.

Source: Seon-Hong Kim and Kenneth B. Stolarsky, *Translations and Extensions of the Nicomachean
Identity*, Journal of Integer Sequences 27 (2024), Article 24.6.3, Proposition 1
(`jis-2024-24.6.3-prop-1`). -/
theorem nicomachean_bagSquare_root_secondDifference_tendsto :
    let t : ℕ → ℝ := fun m => (3 * ((m : ℝ) ^ 2 - 6 * m - 3) +
      Real.sqrt (3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11))) / 24
    let s : ℕ → ℝ := fun m => (3 * ((m : ℝ) ^ 2 - 6 * m - 3) -
      Real.sqrt (3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11))) / 24
    let ρ : ℕ → ℝ := fun m => sSup {x : ℝ | nicomacheanNu
      (((List.range' 1 m).flatMap fun i => (List.range' 1 m).map fun j => ((i * j : ℕ) : ℝ)).map
        (· + x)) = 0}
    Tendsto (fun m => t (m + 2) - 2 * t (m + 1) + t m) atTop (𝓝 ((3 + Real.sqrt 105) / 12)) ∧
      Tendsto (fun m => s (m + 2) - 2 * s (m + 1) + s m) atTop
        (𝓝 ((3 - Real.sqrt 105) / 12)) ∧
      Tendsto (fun m => ρ (m + 2) - 2 * ρ (m + 1) + ρ m) atTop (𝓝 ((3 + Real.sqrt 105) / 12)) := by
  intro t s ρ
  have hf := sqrt_factor_secondDifference_tendsto
  dsimp at hf
  have hp : ∀ m : ℕ, ((3 * (((m + 2 : ℕ) : ℝ) ^ 2 - 6 * (m + 2 : ℕ) - 3)) -
      2 * (3 * (((m + 1 : ℕ) : ℝ) ^ 2 - 6 * (m + 1 : ℕ) - 3)) +
      (3 * ((m : ℝ) ^ 2 - 6 * m - 3))) / 24 = 1 / 4 := by
    intro m
    push_cast
    ring
  have ht_lim : Tendsto (fun m => t (m + 2) - 2 * t (m + 1) + t m) atTop
      (𝓝 ((3 + Real.sqrt 105) / 12)) := by
    have hraw := (tendsto_const_nhds (x := (1 / 4 : ℝ))).add (hf.div_const 24)
    have heq_lim : (1 / 4 : ℝ) + (2 * Real.sqrt 105) / 24 = (3 + Real.sqrt 105) / 12 := by ring
    have heq_fn : (fun m => (1 / 4 : ℝ) +
        (Real.sqrt (3 * (((m + 2 : ℕ) : ℝ) - 1) ^ 2 * (35 * ((m + 2 : ℕ) : ℝ) ^ 2 +
            34 * (m + 2 : ℕ) + 11)) -
          2 * Real.sqrt (3 * (((m + 1 : ℕ) : ℝ) - 1) ^ 2 * (35 * ((m + 1 : ℕ) : ℝ) ^ 2 +
            34 * (m + 1 : ℕ) + 11)) +
          Real.sqrt (3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11))) / 24) =
        fun m => t (m + 2) - 2 * t (m + 1) + t m := by
      funext m
      dsimp [t]
      linarith [hp m]
    rw [heq_fn, heq_lim] at hraw
    exact hraw
  have hs_lim : Tendsto (fun m => s (m + 2) - 2 * s (m + 1) + s m) atTop
      (𝓝 ((3 - Real.sqrt 105) / 12)) := by
    have hraw := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub (hf.div_const 24)
    have heq_lim : (1 / 4 : ℝ) - (2 * Real.sqrt 105) / 24 = (3 - Real.sqrt 105) / 12 := by ring
    have heq_fn : (fun m => (1 / 4 : ℝ) -
        (Real.sqrt (3 * (((m + 2 : ℕ) : ℝ) - 1) ^ 2 * (35 * ((m + 2 : ℕ) : ℝ) ^ 2 +
            34 * (m + 2 : ℕ) + 11)) -
          2 * Real.sqrt (3 * (((m + 1 : ℕ) : ℝ) - 1) ^ 2 * (35 * ((m + 1 : ℕ) : ℝ) ^ 2 +
            34 * (m + 1 : ℕ) + 11)) +
          Real.sqrt (3 * ((m : ℝ) - 1) ^ 2 * (35 * (m : ℝ) ^ 2 + 34 * m + 11))) / 24) =
        fun m => s (m + 2) - 2 * s (m + 1) + s m := by
      funext m
      dsimp [s]
      linarith [hp m]
    rw [heq_fn, heq_lim] at hraw
    exact hraw
  have hev : (fun m => t (m + 2) - 2 * t (m + 1) + t m) =ᶠ[atTop]
      (fun m => ρ (m + 2) - 2 * ρ (m + 1) + ρ m) := by
    refine eventually_atTop.2 ⟨3, fun m hm => ?_⟩
    have h0 : ρ m = t m := bagRoot_sSup_eq hm
    have h1 : ρ (m + 1) = t (m + 1) := bagRoot_sSup_eq (by omega)
    have h2 : ρ (m + 2) = t (m + 2) := bagRoot_sSup_eq (by omega)
    change t (m + 2) - 2 * t (m + 1) + t m = ρ (m + 2) - 2 * ρ (m + 1) + ρ m
    rw [h0, h1, h2]
  exact ⟨ht_lim, hs_lim, ht_lim.congr' hev⟩

/-- **Generating functions for run-and-repeat Nicomachean sequences.** For integers $j, m \ge 1$
let $\sigma(j, m)$ be the integer sequence $(1, 2, \ldots, j + 1, m, \ldots, m)$ in which $m$ is
repeated $2j$ times, and let $\nu$ denote the Nicomachean defect. Call $j \ge 1$ admissible if
$\nu(\sigma(j, m)) = 0$ for some integer $m \ge 1$, let $j_k$ be the $k$-th smallest admissible
integer (counting from $k = 0$), and let $m_k = j_k + \lfloor \sqrt{2j_k^2 + 3j_k + 2} \rfloor$.
Then $\nu(\sigma(j_k, m_k)) = 0$ for every $k$, and in the ring of formal power series over
$\mathbb{Z}$
$$
(X - 1)(1 - 6X + X^2)(1 + 6X + X^2) \sum_{k \ge 0} j_k X^k = X^4 + X^3 - 19X^2 - 5X - 2
$$
and
$$
(1 - X)(1 - 6X + X^2)(1 + 6X + X^2) \sum_{k \ge 0} m_k X^k = 6(1 + X)^2.
$$

Source: Seon-Hong Kim and Kenneth B. Stolarsky, *Translations and Extensions of the Nicomachean
Identity*, Journal of Integer Sequences 27 (2024), Article 24.6.3, Proposition 5
(`jis-2024-24.6.3-prop-5`). -/
theorem nicomachean_run_repeat_generatingFunctions :
    let P : ℕ → Prop := fun j => 0 < j ∧ ∃ m : ℤ, 0 < m ∧
      nicomacheanNu ((List.range' 1 (j + 1)).map (fun i : ℕ => (i : ℤ)) ++
        List.replicate (2 * j) m) = 0
    let J : ℕ → ℕ := Nat.nth P
    let M : ℕ → ℕ := fun k => J k + Nat.sqrt (2 * J k ^ 2 + 3 * J k + 2)
    (∀ k, nicomacheanNu ((List.range' 1 (J k + 1)).map (fun i : ℕ => (i : ℤ)) ++
        List.replicate (2 * J k) (M k : ℤ)) = 0) ∧
      (X - 1) * (1 - 6 * X + X ^ 2) * (1 + 6 * X + X ^ 2) * PowerSeries.mk (fun k => (J k : ℤ)) =
        X ^ 4 + X ^ 3 - 19 * X ^ 2 - 5 * X - 2 ∧
      (1 - X) * (1 - 6 * X + X ^ 2) * (1 + 6 * X + X ^ 2) * PowerSeries.mk (fun k => (M k : ℤ)) =
        6 * (1 + X) ^ 2 := by
  intro P J M
  have hP_mem : ∀ k, P (jSeq k) := by
    intro k
    rcases jSeq_dSeq_spec k with ⟨_, _, hjpos, hsq⟩
    exact (runRepeat_admissible_iff (jSeq k)).2 ⟨hjpos, dSeq k, hsq⟩
  have hP_surj : ∀ j, P j → ∃ k, jSeq k = j := by
    intro j hj
    rcases (runRepeat_admissible_iff j).1 hj with ⟨hjpos, d, hd⟩
    exact jSeq_surj hjpos d hd
  have hP_inf : (Set.ofPred P).Infinite :=
    Set.infinite_of_injective_forall_mem jSeq_strictMono.injective fun k =>
      Set.mem_ofPred.mpr (hP_mem k)
  have hJ_eq : ∀ k, J k = jSeq k := by
    intro k
    have hEqOn : Set.EqOn jSeq J
        {n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card} :=
      Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := P) jSeq
        (fun j hj => by
          obtain ⟨i, hi⟩ := hP_surj j (Set.mem_ofPred.mp hj)
          exact ⟨i, fun hf => absurd hf hP_inf, hi⟩)
        (fun i _ => Set.mem_ofPred.mpr (hP_mem i))
        (jSeq_strictMono.strictMonoOn
          {n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card})
    exact (@hEqOn k fun hf => absurd hf hP_inf).symm
  have hM_eq : ∀ k, M k = jSeq k + dSeq k := by
    intro k
    dsimp [M]
    rw [hJ_eq k, (jSeq_dSeq_spec k).2.2.2, nat_sqrt_sq]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [hJ_eq k, hM_eq k]
    change nicomacheanNu (runRepeat (jSeq k) ((jSeq k + dSeq k : ℕ) : ℤ)) = 0
    rw [nicomacheanNu_runRepeat]
    have hdZ : ((dSeq k : ℕ) : ℤ) ^ 2 =
        2 * (jSeq k : ℤ) ^ 2 + 3 * (jSeq k : ℤ) + 2 := by
      exact_mod_cast (jSeq_dSeq_spec k).2.2.2.symm
    have hzero : (((jSeq k + dSeq k : ℕ) : ℤ) - (jSeq k : ℤ)) ^ 2 -
        (2 * (jSeq k : ℤ) ^ 2 + 3 * (jSeq k : ℤ) + 2) = 0 := by
      push_cast
      linear_combination hdZ
    rw [hzero, mul_zero]
  · have hJfun : (fun k => (J k : ℤ)) = fun k => (jSeq k : ℤ) := by
      funext k
      rw [hJ_eq k]
    rw [hJfun]
    refine generatingFunction_j_aux (fun k => (jSeq k : ℤ)) (by decide) (by decide) (by decide)
      (by decide) (fun k => ?_)
    have h1 := (jSeq_dSeq_spec k).1
    have h2 := (jSeq_dSeq_spec (k + 2)).1
    have h3 := (jSeq_dSeq_spec (k + 4)).1
    have hrec := (uvSeq_rec k).1
    linarith
  · have hMfun : (fun k => (M k : ℤ)) = fun k => ((jSeq k + dSeq k : ℕ) : ℤ) := by
      funext k
      rw [hM_eq k]
    rw [hMfun]
    refine generatingFunction_m_aux (fun k => ((jSeq k + dSeq k : ℕ) : ℤ)) (by decide) (by decide)
      (by decide) (by decide) (fun k => ?_)
    have hj1 := (jSeq_dSeq_spec k).1
    have hj2 := (jSeq_dSeq_spec (k + 2)).1
    have hj3 := (jSeq_dSeq_spec (k + 4)).1
    have hd1 := (jSeq_dSeq_spec k).2.1
    have hd2 := (jSeq_dSeq_spec (k + 2)).2.1
    have hd3 := (jSeq_dSeq_spec (k + 4)).2.1
    have hrec1 := (uvSeq_rec k).1
    have hrec2 := (uvSeq_rec k).2
    push_cast
    linarith

end

end MetaMathlibExt
