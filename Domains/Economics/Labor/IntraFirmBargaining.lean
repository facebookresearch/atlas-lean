/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueFormula
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Intra-firm bargaining and Shapley values

A firm bargains over wages with `n` identical workers. With `j` employees it produces `F(j)`, and a
worker who is not employed gets `w`. Brügemann, Gautier and Menzio compare the payoffs of the
Stole–Zwiebel bargaining game with the Shapley values of the transferable-utility game in which a
coalition of the firm and `k` workers is worth `F(k)` and a coalition of `k` workers is worth `k w`.

## Main definitions

* `firmWorkerGame`: the firm–worker game, with the firm `none` and the workers `some i`.
* `shapleyFirmPayoff`, `szFirmPayoff`, `szWorkerPayoff`: the solutions of the difference
  equations for the firm's Shapley value and for the Stole–Zwiebel payoffs.

## Main statements

* `shapleyFormula_firmWorkerGame`: the firm's Shapley value solves
  `π_j = π_{j-1} + (F(j) - π_{j-1} - j w) / (1 + j)` with `π_0 = F(0)`, and each worker's
  Shapley value is `w + (F(n) - π_{n-1} - n w) / (1 + n)`.
* `stoleZwiebel_payoffs`: the Stole–Zwiebel payoffs are efficient and give the `i`-th worker the
  share `2^{-i}` of the gains from trade; with at least two workers they differ across workers
  when the gains from trade are nonzero, and give the firm less than its Shapley value when the
  last worker's marginal product exceeds `w`.

## Implementation notes

The firm's Shapley value is computed with `shapleyFormula`: the coalitions containing the firm
are the firm with a set of `k` workers, of Shapley weight `k! (n - k)! / (n + 1)!`, so the value is
the average `(1 / (n + 1)) ∑_{k ≤ n} (F(k) - k w)`. The workers' values follow by
symmetry and efficiency. The Stole–Zwiebel payoffs are defined by their difference equations; the
characterization of the subgame perfect equilibria of the Stole–Zwiebel game is not stated. With
`a_j = F(j) - j w` the two difference equations read `π_j = (j π_{j-1} + a_j) / (j + 1)` and
`π̃_j = (1 - 2^{-j}) π̃_{j-1} + 2^{-j} a_j`; when `a` increases, `π_{j-1}`, the average of
`a_0, …, a_{j-1}`, lies below `a_j` and `2^{-j} ≤ 1 / (j + 1)`, so `π̃_j ≤ π_j` by induction.

The source states that the Stole–Zwiebel payoffs differ from the Shapley values for every
`n ≥ 2`, the workers' for every ordering and the firm's. Both claims need a condition. For
`F(0) = 1`, `F(1) = 3`, `F(2) = 4` and `w = 4/3`, which meet the source's assumptions, `G_2 = 0`,
and the firm and both workers get `4/3` in both solutions (see the tests). `stoleZwiebel_payoffs`
compares the workers' payoffs when `G_n ≠ 0`, and the firm's when `F(n) - F(n - 1) > w`.

## References

* B. Brügemann, P. Gautier and G. Menzio, "Intra firm bargaining and Shapley values", *Review of
  Economic Studies* 86(2) (2019), 564–592, read in the published version on the VU Research
  Portal: §2.1 (the environment, p. 568), §2.2 (Theorem 1, (14) and (15), p. 574) and §2.3
  ((16), (17) and the comparison of the two solutions, p. 575).
-/

namespace MathlibExt.Economics.FirmWorkerGameWanted

open MathlibExt.GameTheory.ShapleyValue

set_option linter.unusedVariables false

/-! ### The firm–worker game -/

/-- **The firm–worker transferable-utility game.** There are `n ≥ 1` identical workers,
production `F(j)` is positive and strictly increasing for `0 ≤ j ≤ n`, and the common
outside wage `w` is nonnegative. Strict concavity on the integer employment domain means
that the marginal products `F(j + 1) - F(j)` strictly decrease for `0 ≤ j < n`.

Players are `Option (Fin n)`: `none` is the firm and `some i` is worker `i`. For every
coalition `S`, let `k` be the number of its workers. Its worth is `F(k)` if it contains
the firm, and `k * w` otherwise. In particular, the firm alone has worth `F(0)` and
the empty coalition has worth zero. Values of `F` outside `{0, …, n}` are unused.

Source: B. Brügemann, P. Gautier and G. Menzio, "Intra firm bargaining and Shapley values",
Review of Economic Studies 86(2):564–592 (2019), https://doi.org/10.1093/restud/rdy015,
§2.1 (production and workers’ outside payoffs, p. 568).
Brügemann, Gautier and Menzio (§2.1, p. 568) impose the production assumptions at every
nonnegative employment level; this game uses only levels from zero through `n`. -/
noncomputable def firmWorkerGame (n : ℕ) (hn : 1 ≤ n) (F : ℕ → ℝ)
    (hFpos : ∀ j ∈ Set.Icc 0 n, 0 < F j)
    (hFmono : StrictMonoOn F (Set.Icc 0 n))
    (hFconcave : StrictAntiOn (fun j : ℕ => F (j + 1) - F j) (Set.Ico 0 n))
    (w : ℝ) (hw : 0 ≤ w) :
    { v : CoopGame (Option (Fin n)) //
      ∀ S : Set (Option (Fin n)),
        let k := (Option.some ⁻¹' S).ncard
        (none ∈ S → v.charFun S = F k) ∧
          (none ∉ S → v.charFun S = (k : ℝ) * w) } :=
  open Classical in
  ⟨⟨fun S => if none ∈ S then F (Option.some ⁻¹' S).ncard
      else ((Option.some ⁻¹' S).ncard : ℝ) * w, by simp⟩,
    fun S => ⟨fun h => by simp [h], fun h => by simp [h]⟩⟩

end MathlibExt.Economics.FirmWorkerGameWanted

namespace MathlibExt.Economics.IntraFirmBargaining

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.Economics.FirmWorkerGameWanted

/-! ### The difference equations -/

-- The solution of the difference equation (16) of the source for the firm's Shapley value:
-- `π_0 = F(0)` and `π_j = π_{j-1} + (F(j) - π_{j-1} - j w) / (1 + j)`.
noncomputable def shapleyFirmPayoff (F : ℕ → ℝ) (w : ℝ) : ℕ → ℝ
  | 0 => F 0
  | j + 1 => shapleyFirmPayoff F w j +
      (F (j + 1) - shapleyFirmPayoff F w j - (j + 1 : ℕ) * w) / (1 + (j + 1 : ℕ))

-- The solution of the difference equation (14) of the source for the firm's Stole–Zwiebel payoff:
-- `π̃_0 = F(0)` and `π̃_j = π̃_{j-1} + (F(j) - π̃_{j-1} - j w) / 2^j`.
noncomputable def szFirmPayoff (F : ℕ → ℝ) (w : ℝ) : ℕ → ℝ
  | 0 => F 0
  | j + 1 => szFirmPayoff F w j +
      (F (j + 1) - szFirmPayoff F w j - (j + 1 : ℕ) * w) / 2 ^ (j + 1)

-- The gains from trade `G_n = F(n) - π̃_{n-1} - n w` of the Stole–Zwiebel game with `n` workers.
noncomputable def szGains (F : ℕ → ℝ) (w : ℝ) (n : ℕ) : ℝ :=
  F n - szFirmPayoff F w (n - 1) - n * w

-- The Stole–Zwiebel payoff `w̃_{n,i} = w + G_n / 2^i` of the `i`-th of `n` workers, (15).
noncomputable def szWorkerPayoff (F : ℕ → ℝ) (w : ℝ) (n i : ℕ) : ℝ :=
  w + szGains F w n / 2 ^ i

theorem shapleyFirmPayoff_succ (F : ℕ → ℝ) (w : ℝ) (j : ℕ) :
    shapleyFirmPayoff F w (j + 1) = shapleyFirmPayoff F w j +
      (F (j + 1) - shapleyFirmPayoff F w j - (j + 1 : ℕ) * w) / (1 + (j + 1 : ℕ)) :=
  rfl

theorem szFirmPayoff_succ (F : ℕ → ℝ) (w : ℝ) (j : ℕ) :
    szFirmPayoff F w (j + 1) = szFirmPayoff F w j +
      (F (j + 1) - szFirmPayoff F w j - (j + 1 : ℕ) * w) / 2 ^ (j + 1) :=
  rfl

-- The solution of (16) is the average of `F(k) - k w` over `k ≤ j`.
theorem shapleyFirmPayoff_eq_average (F : ℕ → ℝ) (w : ℝ) (j : ℕ) :
    shapleyFirmPayoff F w j = (∑ k ∈ range (j + 1), (F k - k * w)) / (j + 1 : ℕ) := by
  induction j with
  | zero => simp [shapleyFirmPayoff]
  | succ j ih =>
    rw [shapleyFirmPayoff_succ, ih, sum_range_succ _ (j + 1)]
    generalize ∑ k ∈ range (j + 1), (F k - (k : ℝ) * w) = A
    push_cast
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : 1 + ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-! ### Shapley values of the firm–worker game -/

section Shapley

variable {n : ℕ} {F : ℕ → ℝ} {w : ℝ}

-- A game on the firm and `n` workers with the worths of the firm–worker game.
private def IsFirmWorker (n : ℕ) (F : ℕ → ℝ) (w : ℝ) (v : CoopGame (Option (Fin n))) : Prop :=
  ∀ S : Set (Option (Fin n)),
    (none ∈ S → v.charFun S = F (Option.some ⁻¹' S).ncard) ∧
      (none ∉ S → v.charFun S = ((Option.some ⁻¹' S).ncard : ℝ) * w)

private theorem isFirmWorker_firmWorkerGame (hn : 1 ≤ n)
    (hFpos : ∀ j ∈ Set.Icc 0 n, 0 < F j) (hFmono : StrictMonoOn F (Set.Icc 0 n))
    (hFconcave : StrictAntiOn (fun j : ℕ => F (j + 1) - F j) (Set.Ico 0 n)) (hw : 0 ≤ w) :
    IsFirmWorker n F w (firmWorkerGame n hn F hFpos hFmono hFconcave w hw).1 :=
  (firmWorkerGame n hn F hFpos hFmono hFconcave w hw).2

private theorem ncard_preimage_some (S : Finset (Option (Fin n))) :
    (Option.some ⁻¹' (S : Set (Option (Fin n)))).ncard = (eraseNone S).card := by
  rw [← Set.ncard_coe_finset (eraseNone S)]
  congr 1
  ext a
  simp

private theorem card_eq_of_none_mem {S : Finset (Option (Fin n))} (h : none ∈ S) :
    S.card = (eraseNone S).card + 1 := by
  classical
  rw [← card_insertNone, insertNone_eraseNone, insert_eq_of_mem h]

-- The firm's Shapley value is the average of `F(k) - k w` over `k ≤ n`.
private theorem shapleyFormula_none {v : CoopGame (Option (Fin n))} (hv : IsFirmWorker n F w v) :
    shapleyFormula v none = (∑ k ∈ range (n + 1), (F k - k * w)) / (n + 1 : ℕ) := by
  classical
  rw [shapleyFormula_apply, Fintype.card_option, Fintype.card_fin]
  have hterm : ∀ S ∈ univ.filter (fun S : Finset (Option (Fin n)) => none ∈ S),
      shapleyWeight (n + 1) S.card * (v.charFun ↑S - v.charFun ↑(S.erase none)) =
        (fun T : Finset (Fin n) =>
          shapleyWeight (n + 1) (T.card + 1) * (F T.card - T.card * w)) (eraseNone S) := by
    intro S hS
    have hmem : none ∈ S := (mem_filter.1 hS).2
    have h1 : v.charFun ↑S = F (eraseNone S).card := by
      rw [(hv S).1 (by simpa using hmem), ncard_preimage_some]
    have h2 : v.charFun ↑(S.erase none) = ((eraseNone S).card : ℝ) * w := by
      rw [(hv _).2 (by simp), ncard_preimage_some]
      congr 3
      ext a
      simp
    simp only [h1, h2, card_eq_of_none_mem hmem]
  rw [sum_nbij' (fun S => eraseNone S) (fun T => insertNone T) (fun _ _ => mem_univ _)
    (fun T _ => mem_filter.2 ⟨mem_univ _, none_mem_insertNone⟩)
    (fun S hS => by rw [insertNone_eraseNone, insert_eq_of_mem (mem_filter.1 hS).2])
    (fun T _ => eraseNone_insertNone T)
    (g := fun T : Finset (Fin n) => shapleyWeight (n + 1) (T.card + 1) * (F T.card - T.card * w))
    hterm]
  rw [← powerset_univ, sum_powerset_apply_card
    (fun k => shapleyWeight (n + 1) (k + 1) * (F k - k * w)), card_univ, Fintype.card_fin,
    sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hch : ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℕ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hn0 : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [nsmul_eq_mul, shapleyWeight, Nat.add_sub_cancel, Nat.add_sub_add_right, hfac]
  field_simp
  rw [← hch]

-- A transposition of two workers leaves the firm–worker game unchanged.
private theorem charFun_swap_image {v : CoopGame (Option (Fin n))} (hv : IsFirmWorker n F w v)
    (i j : Fin n) (S : Set (Option (Fin n))) :
    v.charFun (Equiv.swap (some i) (some j) '' S) = v.charFun S := by
  set σ := Equiv.swap (some i) (some j)
  have himage : σ '' S = σ ⁻¹' S := by
    rw [Equiv.image_eq_preimage_symm, Equiv.symm_swap]
  have hnone : σ none = none := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hpre : Option.some ⁻¹' (σ '' S) = Equiv.swap i j ⁻¹' (Option.some ⁻¹' S) := by
    rw [himage]
    ext a
    simp only [Set.mem_preimage, σ]
    rw [Option.some_injective _ |>.swap_apply]
  have hcard : (Option.some ⁻¹' (σ '' S)).ncard = (Option.some ⁻¹' S).ncard := by
    rw [hpre, ← Equiv.image_symm_eq_preimage]
    exact Set.ncard_image_of_injective _ (Equiv.injective _)
  have hmem : none ∈ σ '' S ↔ none ∈ S := by
    rw [himage, Set.mem_preimage, hnone]
  by_cases h : none ∈ S
  · rw [(hv _).1 (hmem.2 h), (hv S).1 h, hcard]
  · rw [(hv _).2 (fun h' => h (hmem.1 h')), (hv S).2 h, hcard]

private theorem shapleyFormula_some_eq {v : CoopGame (Option (Fin n))}
    (hv : IsFirmWorker n F w v) (i j : Fin n) :
    shapleyFormula v (some j) = shapleyFormula v (some i) := by
  have h := shapleyFormula_isSymmetric (Player := Option (Fin n)) (Equiv.swap (some i) (some j))
    v (charFun_swap_image hv i j) (some i)
  rwa [Equiv.swap_apply_left] at h

-- Each worker's Shapley value: by symmetry and efficiency, `(F(n) - π_n) / n`.
private theorem shapleyFormula_some {v : CoopGame (Option (Fin n))} (hn : 1 ≤ n)
    (hv : IsFirmWorker n F w v) (i : Fin n) :
    shapleyFormula v (some i) = (F n - shapleyFormula v none) / n := by
  have heff := shapleyFormula_isEfficient (Player := Option (Fin n)) v
  rw [Fintype.sum_option] at heff
  have hall : ∀ j : Fin n, shapleyFormula v (some j) = shapleyFormula v (some i) :=
    shapleyFormula_some_eq hv i
  simp only [hall, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at heff
  have huniv : v.charFun Set.univ = F n := by
    rw [(hv _).1 (Set.mem_univ _), Set.preimage_univ, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [huniv] at heff
  field_simp
  linarith

/-- **Shapley values of the firm and its workers.** Let `n ≥ 1`, let `F : ℕ → ℝ` be positive,
strictly increasing and strictly concave on `{0, …, n}`, and let `w ≥ 0`. In the firm–worker game
with `n` workers, production `F` and outside wage `w`, the Shapley value of the firm is `π_n`,
where `π_0 = F(0)` and `π_j = π_{j-1} + (F(j) - π_{j-1} - j w) / (1 + j)` for `j ≥ 1`
(`shapleyFirmPayoff`), and the Shapley value of each worker is
`w + (F(n) - π_{n-1} - n w) / (1 + n)`. So the firm and each worker capture the same share
`1 / (1 + n)` of the gains from trade `F(n) - π_{n-1} - n w`.

Source: B. Brügemann, P. Gautier and G. Menzio, *Intra firm bargaining and Shapley values*,
Review of Economic Studies 86(2) (2019), §2.3, (16) and (17) (p. 575), which its footnote 4
attributes to Stole and Zwiebel (1996a, Theorem 4). -/
theorem shapleyFormula_firmWorkerGame (n : ℕ) (hn : 1 ≤ n) (F : ℕ → ℝ)
    (hFpos : ∀ j ∈ Set.Icc 0 n, 0 < F j) (hFmono : StrictMonoOn F (Set.Icc 0 n))
    (hFconcave : StrictAntiOn (fun j : ℕ => F (j + 1) - F j) (Set.Ico 0 n)) (w : ℝ)
    (hw : 0 ≤ w) :
    shapleyFormula (firmWorkerGame n hn F hFpos hFmono hFconcave w hw).1 none =
        shapleyFirmPayoff F w n ∧
      ∀ i : Fin n, shapleyFormula (firmWorkerGame n hn F hFpos hFmono hFconcave w hw).1 (some i) =
        w + (F n - shapleyFirmPayoff F w (n - 1) - n * w) / (1 + n) := by
  have hv := isFirmWorker_firmWorkerGame hn hFpos hFmono hFconcave hw
  have hfirm : shapleyFormula (firmWorkerGame n hn F hFpos hFmono hFconcave w hw).1 none =
      shapleyFirmPayoff F w n := by
    rw [shapleyFormula_none hv, shapleyFirmPayoff_eq_average]
  refine ⟨hfirm, fun i => ?_⟩
  rw [shapleyFormula_some hn hv, hfirm]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [shapleyFirmPayoff_succ, Nat.add_sub_cancel]
  have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (1 + ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp
  ring

end Shapley

/-! ### The Stole–Zwiebel payoffs -/

section StoleZwiebel

variable {F : ℕ → ℝ} {w : ℝ}

private theorem sum_one_div_two_pow (n : ℕ) : ∑ i ∈ Icc 1 n, (1 / 2 ^ i : ℝ) = 1 - 1 / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    field_simp
    ring

-- Efficiency of the Stole–Zwiebel payoffs.
private theorem szFirmPayoff_add_sum (n : ℕ) (hn : 1 ≤ n) :
    szFirmPayoff F w n + ∑ i ∈ Icc 1 n, szWorkerPayoff F w n i = F n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsum : ∑ i ∈ Icc 1 (m + 1), szWorkerPayoff F w (m + 1) i =
      ((m + 1 : ℕ) : ℝ) * w + szGains F w (m + 1) * (1 - 1 / 2 ^ (m + 1)) := by
    rw [← sum_one_div_two_pow, mul_sum]
    simp only [szWorkerPayoff, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [hsum, szFirmPayoff_succ]
  simp only [szGains, Nat.add_sub_cancel]
  field_simp
  ring

-- The payoffs of distinct workers differ when the gains from trade are nonzero.
private theorem szWorkerPayoff_injOn (n : ℕ) (hG : szGains F w n ≠ 0) :
    Set.InjOn (szWorkerPayoff F w n) (Set.Icc 1 n) := by
  intro i _ j _ h
  simp only [szWorkerPayoff, add_right_inj] at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h2 : (2 : ℝ) ^ j = 2 ^ i := mul_left_cancel₀ hG h
  exact (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h2).symm

private theorem add_two_le_two_pow (j : ℕ) : j + 2 ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

private theorem add_two_lt_two_pow {j : ℕ} (hj : 1 ≤ j) : j + 2 < 2 ^ (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j _ ih => rw [pow_succ]; omega

-- Net output `a_k = F(k) - k w` increasing along `0, …, n`.
private theorem net_lt {n : ℕ} (hmono : ∀ k < n, F k - k * w < F (k + 1) - (k + 1 : ℕ) * w) :
    ∀ {k m : ℕ}, k < m → m ≤ n → F k - k * w < F m - m * w := by
  intro k m hkm hmn
  induction m, hkm using Nat.le_induction with
  | base => exact_mod_cast hmono k (by omega)
  | succ m hkm ih =>
    have := hmono m (by omega)
    push_cast at this ⊢
    linarith [ih (by omega)]

-- The firm's Shapley payoff with `j` workers is below the net output with `j + 1` workers.
private theorem shapleyFirmPayoff_lt {n : ℕ}
    (hmono : ∀ k < n, F k - k * w < F (k + 1) - (k + 1 : ℕ) * w) {j : ℕ} (hj : j + 1 ≤ n) :
    shapleyFirmPayoff F w j < F (j + 1) - (j + 1 : ℕ) * w := by
  rw [shapleyFirmPayoff_eq_average, div_lt_iff₀ (by positivity)]
  calc ∑ k ∈ range (j + 1), (F k - k * w)
      < ∑ k ∈ range (j + 1), (F (j + 1) - (j + 1 : ℕ) * w) :=
        sum_lt_sum_of_nonempty nonempty_range_add_one fun k hk =>
          net_lt hmono (Nat.lt_succ_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk))) hj
    _ = (F (j + 1) - (j + 1 : ℕ) * w) * (j + 1 : ℕ) := by rw [sum_const, card_range, nsmul_eq_mul,
        mul_comm]

-- With increasing net output, the firm's Stole–Zwiebel payoff is at most its Shapley payoff, and
-- below it from two workers on.
private theorem szFirmPayoff_le_shapleyFirmPayoff {n : ℕ}
    (hmono : ∀ k < n, F k - k * w < F (k + 1) - (k + 1 : ℕ) * w) :
    ∀ j ≤ n, szFirmPayoff F w j ≤ shapleyFirmPayoff F w j ∧
      (2 ≤ j → szFirmPayoff F w j < shapleyFirmPayoff F w j) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨le_of_eq rfl, by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨hle, -⟩ := ih (by omega)
    have ha := shapleyFirmPayoff_lt hmono hj
    set a := F (j + 1) - (j + 1 : ℕ) * w
    set c : ℝ := (2 ^ (j + 1))⁻¹
    set d : ℝ := (1 + (j + 1 : ℕ))⁻¹
    have hid : szFirmPayoff F w (j + 1) - shapleyFirmPayoff F w (j + 1) =
        (1 - c) * (szFirmPayoff F w j - shapleyFirmPayoff F w j) -
          (d - c) * (a - shapleyFirmPayoff F w j) := by
      rw [szFirmPayoff_succ, shapleyFirmPayoff_succ]
      simp only [c, d, a, div_eq_mul_inv]
      ring
    have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hdc : c ≤ d := by
      refine inv_anti₀ (by positivity) ?_
      have := add_two_le_two_pow j
      exact_mod_cast (show 1 + (j + 1) ≤ 2 ^ (j + 1) by omega)
    have h1 : (1 - c) * (szFirmPayoff F w j - shapleyFirmPayoff F w j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    refine ⟨by nlinarith, fun h2 => ?_⟩
    have hdc' : c < d := by
      refine inv_strictAnti₀ (by positivity) ?_
      have := add_two_lt_two_pow (show 1 ≤ j by omega)
      exact_mod_cast (show 1 + (j + 1) < 2 ^ (j + 1) by omega)
    nlinarith

/-- **Stole–Zwiebel payoff formulas and comparison with Shapley values.** Let `n ≥ 1`, let
`F : ℕ → ℝ` be positive, strictly increasing and strictly concave on `{0, …, n}`, and let `w ≥ 0`.
Let `π̃_0 = F(0)` and `π̃_j = π̃_{j-1} + G_j / 2^j` with `G_j = F(j) - π̃_{j-1} - j w` for `j ≥ 1`
(`szFirmPayoff`, `szGains`), and let the `i`-th of the `n` workers receive
`w̃_{n,i} = w + G_n / 2^i` (`szWorkerPayoff`). Then:
* the payoffs are efficient: `π̃_n + ∑_{i=1}^n w̃_{n,i} = F(n)`;
* the `i`-th worker captures the share `2^{-i}` of the gains from trade `G_n`, that is,
  `w̃_{n,i} = w + G_n / 2^i`, and the firm captures the share `2^{-n}`, that is,
  `π̃_n = π̃_{n-1} + G_n / 2^n`;
* if `n ≥ 2` and `G_n ≠ 0`, the payoffs `w̃_{n,1}, …, w̃_{n,n}` are pairwise distinct, and some
  worker's payoff `w̃_{n,i+1}` differs from the Shapley value of worker `i` in the firm–worker
  game;
* if `n ≥ 2` and the last worker's marginal product exceeds the outside wage,
  `F(n) - F(n - 1) > w`, then the firm's payoff `π̃_n` is less than its Shapley value in the
  firm–worker game.

Brügemann, Gautier and Menzio identify these formulas as subgame-perfect equilibrium payoffs when
the gains from trade are nonnegative and the breakdown probability tends to zero (Theorem 1). That
equilibrium characterization is not proved here. Their §2.3 compares the payoffs for two or more
workers without excluding zero gains or assuming that the last worker's marginal product exceeds the
outside wage.

Source: B. Brügemann, P. Gautier and G. Menzio, *Intra firm bargaining and Shapley values*,
Review of Economic Studies 86(2) (2019), §2.2, Theorem 1, (14) and (15) (p. 574), and §2.3
(p. 575). -/
theorem stoleZwiebel_payoffs (n : ℕ) (hn : 1 ≤ n) (F : ℕ → ℝ)
    (hFpos : ∀ j ∈ Set.Icc 0 n, 0 < F j) (hFmono : StrictMonoOn F (Set.Icc 0 n))
    (hFconcave : StrictAntiOn (fun j : ℕ => F (j + 1) - F j) (Set.Ico 0 n)) (w : ℝ)
    (hw : 0 ≤ w) :
    szFirmPayoff F w n + ∑ i ∈ Icc 1 n, szWorkerPayoff F w n i = F n ∧
      (∀ i, szWorkerPayoff F w n i = w + szGains F w n / 2 ^ i) ∧
      szFirmPayoff F w n = szFirmPayoff F w (n - 1) + szGains F w n / 2 ^ n ∧
      (2 ≤ n → szGains F w n ≠ 0 →
        Set.InjOn (szWorkerPayoff F w n) (Set.Icc 1 n) ∧
          ∃ i : Fin n, szWorkerPayoff F w n (i + 1) ≠
            shapleyFormula (firmWorkerGame n hn F hFpos hFmono hFconcave w hw).1 (some i)) ∧
      (2 ≤ n → w < F n - F (n - 1) →
        szFirmPayoff F w n <
          shapleyFormula (firmWorkerGame n hn F hFpos hFmono hFconcave w hw).1 none) := by
  obtain ⟨hfirm, hworker⟩ := shapleyFormula_firmWorkerGame n hn F hFpos hFmono hFconcave w hw
  refine ⟨szFirmPayoff_add_sum n hn, fun i => rfl, ?_, fun h2 hG => ?_, fun h2 hlast => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [szFirmPayoff_succ, szGains, Nat.add_sub_cancel]
  · have hinj := szWorkerPayoff_injOn n hG
    refine ⟨hinj, ?_⟩
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    have h01 := hall ⟨0, by omega⟩
    have h11 := hall ⟨1, by omega⟩
    rw [hworker] at h01 h11
    have heq : szWorkerPayoff F w n 1 = szWorkerPayoff F w n 2 := by
      simpa using h01.trans h11.symm
    have := hinj (by simp; omega) (by simp; omega) heq
    omega
  · have hmono : ∀ k < n, F k - k * w < F (k + 1) - (k + 1 : ℕ) * w := by
      intro k hk
      have hmarg : w < F (k + 1) - F k := by
        rcases Nat.lt_or_ge (k + 1) n with hlt | hge
        · have := hFconcave (a := k) (b := n - 1) (by simp; omega) (by simp; omega) (by omega)
          simp only at this
          rw [Nat.sub_add_cancel (by omega)] at this
          linarith
        · obtain rfl : n = k + 1 := by omega
          simpa using hlast
      push_cast
      linarith
    rw [hfirm]
    exact (szFirmPayoff_le_shapleyFirmPayoff hmono n le_rfl).2 h2

end StoleZwiebel

end MathlibExt.Economics.IntraFirmBargaining
