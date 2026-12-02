/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallisMean
public import MathlibExt.Probability.Statistics.ExchangeableQuadraticForm
public import MathlibExt.Probability.Statistics.KruskalWallisQuadraticForm
public import MathlibExt.Probability.Statistics.KruskalWallisFourthMomentKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact null variance of the Kruskal–Wallis statistic

The centered rank fourth moments are contracted against the group-average
projection minus the constant projection. Polynomial forms of the mixed
moments include `N = 2,3` without dividing by `N-2` or `N-3`.

## References

* W. H. Kruskal, "A nonparametric test for the several sample problem",
  Ann. Math. Statist. 23 (1952), 525–540, p. 535, equations (6.2)–(6.5).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Probability.Statistics.KruskalWallis

open WantedExt.Probability.Statistics.KruskalWallisWanted
open ExchangeableQuadraticForm

variable {C N : ℕ}

private def rankCentered (N : ℕ) (a : Fin N) : ℝ :=
  ((a : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2

private def moment4 (n : ℝ) : ℝ := (n ^ 2 - 1) * (3 * n ^ 2 - 7) / 240
private def moment31 (n : ℝ) : ℝ := -(n + 1) * (3 * n ^ 2 - 7) / 240
private def moment22 (n : ℝ) : ℝ := (n + 1) * (5 * n ^ 3 - 9 * n ^ 2 - 5 * n + 21) / 720
private def moment211 (n : ℝ) : ℝ := -(n + 1) * (n - 3) * (5 * n + 7) / 720
private def moment1111 (n : ℝ) : ℝ := (n + 1) * (5 * n + 7) / 240

private lemma variance_scalar (n c t : ℝ) (hn : n ≠ 0) (hnp : n + 1 ≠ 0) :
    let s := c - 1
    let d := t - (2 * c - 1) / n
    (12 / (n * (n + 1))) ^ 2 *
        (d * moment4 n - 4 * d * moment31 n + (s ^ 2 + 2 * s - 3 * d) * moment22 n +
          (-2 * s ^ 2 - 4 * s + 12 * d) * moment211 n +
          (s ^ 2 + 2 * s - 6 * d) * moment1111 n) - s ^ 2 =
      2 * (c - 1) - 2 * (3 * c ^ 2 - 6 * c + n * (2 * c ^ 2 - 6 * c + 1)) /
        (5 * n * (n + 1)) - 6 / 5 * t := by
  dsimp [moment4, moment31, moment22, moment211, moment1111]
  field_simp [hn, hnp]
  ring

private lemma average_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, permAverage (f i) := by
  simp only [permAverage, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma average_const_mul (a : ℝ) (f : Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => a * f σ) = a * permAverage f := by
  simp only [permAverage, ← Finset.mul_sum, mul_div_assoc]

private lemma average_add (f g : Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => f σ + g σ) = permAverage f + permAverage g := by
  simp only [permAverage, Finset.sum_add_distrib, add_div]

private lemma average_sub (f g : Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => f σ - g σ) = permAverage f - permAverage g := by
  simp only [permAverage, Finset.sum_sub_distrib, sub_div]

private lemma average_const (a : ℝ) : permAverage (fun _ : Equiv.Perm (Fin N) => a) = a := by
  have h : (N.factorial : ℝ) ≠ 0 := by positivity
  simp only [permAverage, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma average_sq_sub (f : Equiv.Perm (Fin N) → ℝ) (a : ℝ)
    (hmean : permAverage f = a) :
    permAverage (fun σ => (f σ - a) ^ 2) = permAverage (fun σ => f σ ^ 2) - a ^ 2 := by
  have hexpand : (fun σ => (f σ - a) ^ 2) = fun σ => f σ ^ 2 - 2 * a * f σ + a ^ 2 := by
    funext σ
    ring
  rw [hexpand, average_add, average_sub, average_const_mul, average_const, hmean]
  ring

private lemma variance_from_data (g : Fin N → Fin C) (hN : 2 ≤ N)
    (hn : ∀ i, 0 < sampleSize g i) (A : Fin N → Fin N → ℝ)
    (hsymm : ∀ i j, A i j = A j i) (hrow : ∀ i, ∑ j, A i j = 0)
    (htrace : ∑ i, A i i = (C : ℝ) - 1)
    (hsquare : (∑ i, ∑ j, A i j ^ 2) = (C : ℝ) - 1)
    (hdiag : (∑ i, A i i ^ 2) =
      (∑ i, 1 / (sampleSize g i : ℝ)) - (2 * C - 1) / N)
    (hH : ∀ σ, kruskalWallis g σ = 12 / ((N : ℝ) * (N + 1)) *
      ∑ i, ∑ j, A i j * rankCentered N (σ i) * rankCentered N (σ j))
    (hkernel : ∀ i j k l, permAverage (fun σ =>
        rankCentered N (σ i) * rankCentered N (σ j) *
          rankCentered N (σ k) * rankCentered N (σ l)) =
      fourthMomentKernel (moment4 N) (moment31 N) (moment22 N) (moment211 N)
        (moment1111 N) i j k l) :
    permAverage (fun σ => (kruskalWallis g σ - (C - 1)) ^ 2) =
      2 * (C - 1) - 2 * (3 * C ^ 2 - 6 * C + N * (2 * C ^ 2 - 6 * C + 1)) /
        (5 * N * (N + 1)) - 6 / 5 * ∑ i, 1 / (sampleSize g i : ℝ) := by
  classical
  let Q : Equiv.Perm (Fin N) → ℝ := fun σ =>
    ∑ i, ∑ j, A i j * rankCentered N (σ i) * rankCentered N (σ j)
  let r : ℝ := C - 1
  let d : ℝ := (∑ i, 1 / (sampleSize g i : ℝ)) - (2 * C - 1) / N
  have hQ : permAverage (fun σ => Q σ ^ 2) =
      d * moment4 N - 4 * d * moment31 N + (r ^ 2 + 2 * r - 3 * d) * moment22 N +
        (-2 * r ^ 2 - 4 * r + 12 * d) * moment211 N +
          (r ^ 2 + 2 * r - 6 * d) * moment1111 N := by
    calc
      _ = ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l *
          fourthMomentKernel (moment4 N) (moment31 N) (moment22 N) (moment211 N)
            (moment1111 N) i j k l := by
        simp only [Q, sq_quadraticForm, average_sum, average_const_mul, hkernel]
      _ = _ := by
        have hc := contract_fourthMomentKernel A hsymm hrow
          (moment4 N) (moment31 N) (moment22 N) (moment211 N) (moment1111 N)
        simpa only [htrace, hsquare, hdiag, r, d] using hc
  have hHfun : kruskalWallis g = fun σ => 12 / ((N : ℝ) * (N + 1)) * Q σ :=
    funext hH
  rw [average_sq_sub _ _ (kruskalWallis_mean g hN hn)]
  have hHsq : permAverage (fun σ => kruskalWallis g σ ^ 2) =
      (12 / ((N : ℝ) * (N + 1))) ^ 2 * permAverage (fun σ => Q σ ^ 2) := by
    simp only [hHfun, mul_pow, average_const_mul]
  rw [hHsq, hQ]
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNp : (N : ℝ) + 1 ≠ 0 := by positivity
  exact variance_scalar N C (∑ i, 1 / (sampleSize g i : ℝ)) hN0 hNp

/-- The exact null variance of the Kruskal–Wallis statistic for nonempty
groups and at least two ranked positions, including the dimensions two and
three where four distinct positions do not exist.

Source: W. H. Kruskal, "A nonparametric test for the several sample problem",
Ann. Math. Statist. 23 (1952), 525–540, p. 535, equations (6.2)–(6.5). -/
theorem kruskalWallis_variance (g : Fin N → Fin C) (hN : 2 ≤ N)
    (hn : ∀ i, 0 < sampleSize g i) :
    permAverage (fun σ => (kruskalWallis g σ - (C - 1)) ^ 2) =
      2 * (C - 1) - 2 * (3 * C ^ 2 - 6 * C + N * (2 * C ^ 2 - 6 * C + 1)) /
        (5 * N * (N + 1)) - 6 / 5 * ∑ i, 1 / (sampleSize g i : ℝ) := by
  have hNp : 0 < N := by omega
  refine variance_from_data g hN hn (groupRankProjector g)
    (groupRankProjector_symmetric g) (groupRankProjector_row_sum g hNp hn)
    (groupRankProjector_trace g hNp hn) (groupRankProjector_square_sum g hNp hn)
    (groupRankProjector_diagonal_square_sum g hNp hn) ?_ ?_
  · intro σ
    simpa only [rankCentered] using kruskalWallis_eq_projector_quadraticForm g hNp hn σ
  · intro i j k l
    simpa only [rankCentered, moment4, moment31, moment22, moment211, moment1111] using
      centered_rank_fourth_moment_kernel hN i j k l

end MathlibExt.Probability.Statistics.KruskalWallis

namespace WantedExt.Probability.Statistics.KruskalWallisWanted

open MathlibExt.Probability.Statistics

variable {C N : ℕ}

/-- **Null mean and variance of `H`.** For an assignment `g` of
`N ≥ 2` positions to `C` samples of sizes `n_i ≥ 1`, under the uniform law on rankings,
`E H = C - 1` and
`Var H = 2 (C - 1) - 2 (3C² - 6C + N (2C² - 6C + 1)) / (5 N (N + 1)) - (6/5) ∑_i 1 / n_i`.

Sources: W. H. Kruskal, "A nonparametric test for the several sample problem", Ann. Math. Statist.
23 (1952) 525–540, p. 526 and p. 535, equations (6.2)–(6.5). -/
public theorem kruskalWallis_mean_variance (g : Fin N → Fin C) (hN : 2 ≤ N)
    (hn : ∀ i, 0 < sampleSize g i) :
    KruskalWallis.permAverage (kruskalWallis g) = C - 1 ∧
      KruskalWallis.permAverage (fun σ => (kruskalWallis g σ - (C - 1)) ^ 2) =
        2 * (C - 1) - 2 * (3 * C ^ 2 - 6 * C + N * (2 * C ^ 2 - 6 * C + 1)) / (5 * N * (N + 1)) -
          6 / 5 * ∑ i, 1 / (sampleSize g i : ℝ) := by
  exact ⟨KruskalWallis.kruskalWallis_mean g hN hn, KruskalWallis.kruskalWallis_variance g hN hn⟩

end WantedExt.Probability.Statistics.KruskalWallisWanted
