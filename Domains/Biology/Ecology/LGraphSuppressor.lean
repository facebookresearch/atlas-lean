/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IsothermalTheorem
public import Domains.Biology.Ecology.LGraphSuppressor.Six
public import Domains.Biology.Ecology.LGraphSuppressor.Eight
public import Domains.Biology.Ecology.LGraphSuppressor.Ten
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# ℓ-graphs are suppressors of selection

Under the birth-death Moran process with a single mutant placed at a uniformly random vertex, the
ℓ-graphs `ℓ_6`, `ℓ_8` and `ℓ_10` (`lGraph 2`, `lGraph 3`, `lGraph 4`) are suppressors of
selection: for a mutant of fitness `r > 1` against residents of fitness `1`, the fixation
probability is smaller than the fixation probability `moranFixation r N = (1 - r⁻¹) / (1 - r⁻ᴺ)`
of the well-mixed population of the same size `N = 2n + 2`, and for `0 < r < 1` it is larger.
This is the computer-aided theorem of Alcalde Cuesta, González Sequeiros and Lozano Rojo.

## Main results

* `lGraph_suppressor`: the theorem, for `n = 2, 3, 4`.

## Implementation notes

For each graph, `fixationProb_lGraph_eq_of_certificate` turns the certificate of the lumped
absorption equations (`lumpedCut_lGraphSix`, `lumpedCut_lGraphEight`, `lumpedCut_lGraphTen`) into
the exact fixation probability `(2n Q(0,0,1,0) + 2 Q(0,0,0,1)) / ((2n + 2) D)`, a quotient of
integer polynomials of degree `17`, `31` and `49` in `r`. Its difference with the well-mixed
fixation probability has numerator `-(r - 1)² rᵏ G(r)` for a polynomial `G` whose coefficients are
all positive (`lGraphSix_gap`, `lGraphEight_gap`, `lGraphTen_gap`), so its sign is that of `1 - r`
for `r > 0`. At `r = 1` both fixation probabilities are `1/N`, while `moranFixation 1 N` is `0`, as
`0 / 0` is read as `0`; the theorem is stated for `r ≠ 1`, as in the source.

`fixationProb_lGraphSix`, the exact fixation probability on `ℓ_6`, is a supporting public lemma.

## References

* F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Suppressors of selection*, PLoS ONE
  12(7) (2017) e0180549, Introduction, Eq. (1); Results ("Graphs ℓ6, ℓ8 and ℓ10 are suppressors of
  selection"); Methods, Eqs. (4)–(7); <https://doi.org/10.1371/journal.pone.0180549>.
-/

@[expose] public section

open Domains.Biology.Ecology.BirthDeathMoranLumping

namespace Domains.Biology.Ecology.LGraphSuppressor

-- The well-mixed fixation probability of a single mutant, as a rational function of `r`.
private theorem moranFixation_eq {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation r N =
      r ^ (N - 1) * (r - 1) / (r ^ N - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation, Nat.add_sub_cancel]
  have hr0 : r ≠ 0 := hr.ne'
  rw [inv_pow]
  field_simp
  ring

-- The comparison with the well-mixed population from a polynomial identity: if
-- `X (r^N - 1) - N D r^(N-1) (r - 1) = -((r - 1)² R)` with `D, R > 0`, then `X / (N D)` is below
-- `moranFixation r N` for `r > 1` and above it for `r < 1`.
private theorem moranFixation_comparison {N : ℕ} (hN : 1 ≤ N) {r X D R : ℝ} (hr : 0 < r)
    (hD : 0 < D) (hR : 0 < R)
    (hid : X * (r ^ N - 1) - N * D * r ^ (N - 1) * (r - 1) = -((r - 1) ^ 2 * R)) :
    (1 < r → X / (N * D) <
      WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation r N) ∧
    (r < 1 → WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation r N <
      X / (N * D)) := by
  rw [moranFixation_eq hN hr]
  have hND : 0 < (N : ℝ) * D := mul_pos (by exact_mod_cast hN) hD
  have hpow : 0 < r ^ (N - 1) := pow_pos hr _
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have hrN : 0 < r ^ N - 1 := sub_pos.2 (one_lt_pow₀ h1 (by omega))
    rw [div_lt_div_iff₀ hND hrN]
    have hsq : 0 < (r - 1) ^ 2 := by positivity
    nlinarith [mul_pos hsq hR]
  · have hrN : r ^ N - 1 < 0 := sub_neg.2 (pow_lt_one₀ hr.le h1 (by omega))
    have hsq : 0 < (r - 1) ^ 2 := by
      have : r - 1 ≠ 0 := by linarith
      positivity
    rw [show r ^ (N - 1) * (r - 1) / (r ^ N - 1) = r ^ (N - 1) * (1 - r) / (1 - r ^ N) by
      rw [← neg_div_neg_eq]; ring_nf]
    rw [div_lt_div_iff₀ (by linarith) hND]
    nlinarith [mul_pos hsq hR]

-- From a certificate and its gap identity to the comparison with the well-mixed population.
private theorem suppressor_of_certificate {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Q : ℕ → ℕ → ℕ → ℕ → ℝ} {D G : ℝ} {k : ℕ} (hD : 0 < D) (hG : 0 < G)
    (h0 : Q 0 0 0 0 = 0) (h1 : Q n 1 n 1 = D)
    (hcut : ∀ k₀ ≤ n, ∀ b₀ ≤ 1, ∀ k₁ ≤ n, ∀ b₁ ≤ 1, k₀ < k₁ ∨ (k₀ = k₁ ∧ b₀ ≤ b₁) →
      ¬(k₀ = 0 ∧ b₀ = 0 ∧ k₁ = 0 ∧ b₁ = 0) → ¬(k₀ = n ∧ b₀ = 1 ∧ k₁ = n ∧ b₁ = 1) →
      lumpedCut lGraphClassAdj (lGraphClassSize n) (lGraphClassDegree n) (fun _ => r)
        (fun _ => 1) (lGraphPsi Q) (lGraphState k₀ b₀ k₁ b₁) = 0)
    (hgap : (2 * n * Q 0 0 1 0 + 2 * Q 0 0 0 1) * (r ^ (2 * n + 2) - 1) -
        (2 * n + 2) * D * r ^ (2 * n + 1) * (r - 1) = -((r - 1) ^ 2 * (r ^ k * G))) :
    (1 < r → BirthDeathMoran.fixationProb (lGraph n) (fun _ => r) (fun _ => 1) <
      WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation r (2 * n + 2)) ∧
    (r < 1 → WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation r (2 * n + 2) <
      BirthDeathMoran.fixationProb (lGraph n) (fun _ => r) (fun _ => 1)) := by
  rw [fixationProb_lGraph_eq_of_certificate hn hr hD.ne' h0 h1 hcut]
  have hcast : ((2 * n + 2 : ℕ) : ℝ) = 2 * n + 2 := by push_cast; ring
  have h := moranFixation_comparison (N := 2 * n + 2) (by omega) hr hD (by positivity)
    (X := 2 * n * Q 0 0 1 0 + 2 * Q 0 0 0 1) (R := r ^ k * G)
    (by rw [hcast, show 2 * n + 2 - 1 = 2 * n + 1 by omega]; exact hgap)
  rw [hcast] at h
  exact h

-- The exact fixation probability on `ℓ_6`, from its certificate.
theorem fixationProb_lGraphSix {r : ℝ} (hr : 0 < r) :
    BirthDeathMoran.fixationProb (lGraph 2) (fun _ => r) (fun _ => 1) =
      (2 * 2 * lGraphSixNum r 0 0 1 0 + 2 * lGraphSixNum r 0 0 0 1) /
        ((2 * 2 + 2) * lGraphSixDen r) := by
  have hD : 0 < lGraphSixDen r := by unfold lGraphSixDen; positivity
  have := fixationProb_lGraph_eq_of_certificate (n := 2) (by norm_num) hr hD.ne'
    (lGraphSixNum_zero r) (lGraphSixNum_full r) (lumpedCut_lGraphSix r)
  rw [this]
  norm_num

/-- **ℓ-graphs are suppressors of selection.** Let `n ∈ {2, 3, 4}`, so that `lGraph n` is one of the
ℓ-graphs `ℓ_6`, `ℓ_8`, `ℓ_10` on `N = 2n + 2` vertices, and let `r > 0`. Under the birth-death
Moran process with mutant fitness `r`, resident fitness `1` and a single mutant placed at a
uniformly random vertex, the fixation probability `Φ_{ℓ_N}(r)` is smaller than the fixation
probability `Φ_0(r) = (1 - r⁻¹) / (1 - r⁻ᴺ)` of the well-mixed population of size `N` when `r > 1`,
and larger when `r < 1`.

Source: F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Suppressors of selection*,
PLoS ONE 12(7) (2017) e0180549, Introduction, Eq. (1); Results ("Graphs ℓ6, ℓ8 and ℓ10 are
suppressors of selection"); Methods, Eqs. (4)–(7). -/
theorem lGraph_suppressor {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 4) {r : ℝ} (hr : 0 < r) :
    (1 < r → BirthDeathMoran.fixationProb (lGraph n) (fun _ => r) (fun _ => 1) <
      WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation r (2 * n + 2)) ∧
    (r < 1 → WantedExt.Biology.Ecology.IsothermalTheoremWanted.moranFixation r (2 * n + 2) <
      BirthDeathMoran.fixationProb (lGraph n) (fun _ => r) (fun _ => 1)) := by
  rcases hn with rfl | rfl | rfl
  · refine suppressor_of_certificate (D := lGraphSixDen r) (G := lGraphSixGap r) (k := 5)
      (by norm_num) hr (by unfold lGraphSixDen; positivity)
      (by unfold lGraphSixGap; positivity) (lGraphSixNum_zero r) (lGraphSixNum_full r)
      (lumpedCut_lGraphSix r) ?_
    have h := lGraphSix_gap r
    norm_num at h ⊢
    linear_combination h
  · refine suppressor_of_certificate (D := lGraphEightDen r) (G := lGraphEightGap r) (k := 7)
      (by norm_num) hr (by unfold lGraphEightDen; positivity)
      (by unfold lGraphEightGap; positivity) (lGraphEightNum_zero r) (lGraphEightNum_full r)
      (lumpedCut_lGraphEight r) ?_
    have h := lGraphEight_gap r
    norm_num at h ⊢
    linear_combination h
  · refine suppressor_of_certificate (D := lGraphTenDen r) (G := lGraphTenGap r) (k := 9)
      (by norm_num) hr (by unfold lGraphTenDen; positivity)
      (by unfold lGraphTenGap; positivity) (lGraphTenNum_zero r) (lGraphTenNum_full r)
      (lumpedCut_lGraphTen r) ?_
    have h := lGraphTen_gap r
    norm_num at h ⊢
    linear_combination h

end Domains.Biology.Ecology.LGraphSuppressor
