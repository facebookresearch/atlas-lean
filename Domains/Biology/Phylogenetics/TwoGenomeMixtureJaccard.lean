/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.JukesCantor
public import MathlibExt.Combinatorics.OrderedJaccard

/-!
# Jaccard distance of a two-genome mixture

For three finite sets of the same positive size, inclusion–exclusion determines the transformed
Jaccard similarity of the union of the first two sets to the third. No mutation model is needed.
For positive window length, the single-genome estimator inverts the model on the closed unit
interval. Substituting four modeled overlap counts gives the simplified two-genome distance;
the substitution for the triple intersection is an approximation, not a finite-set identity.

For ordered nonnegative tree distances `d₁ ≤ d₂` of perimeter at most two and `k > 0`,
Proposition 1 bounds `h(d₁)` below by `1 - (3/2)^(1/k)(1-z)` and above by a nonnegative root
of `upperCurve k u = (1-z)^k`, where `z = mixtureDist k d₁ d₂ d₃`. For `k ≥ 2` a root exists
in `[0, 2/3]`, and the proof does not assume that `1-2u` is positive. Appendix 1's symmetric
tree configuration need not attain the bound: in general `h(2d) ≠ 2h(d)`.

For `k > 0` and nonnegative tree distances, the two constituent references tie. Reference `A`
has a smaller model distance than every reference `R` at positive distance from both constituents;
it is the unique minimizer if every other reference satisfies this condition. Arbitrary observed
sets need not rank this way: a third size-`n` subset of the union also attains the minimum.
Here `h(d) = jukesCantorP d` is the unit-rate Jukes–Cantor mismatch probability, independent of
the initial base (`jukesCantorP_eq_pDiff`). At negative `d`, `h(d) < 0` is not a probability.

Source: M. Balaban and S. Mirarab, *Phylogenetic double placement of mixed samples*,
[doi:10.1093/bioinformatics/btaa489](https://doi.org/10.1093/bioinformatics/btaa489),
§§2.1–2.2, equations (1)–(4), Propositions 1–2 and Corollary 3.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TwoGenomeMixtureJaccard

/-- For a positive window length `k` and a Jaccard similarity `J ∈ [0,1]`, equation (1)
returns the per-site distance estimate `1 - (2J/(1+J))^(1/k)`. The formula is totalized
outside its statistical domain. -/
noncomputable def jaccardDistEstimator (k : ℕ) (J : ℝ) : ℝ :=
  1 - (2 * J / (1 + J)) ^ (1 / (k : ℝ))

/-- For a branch of length `d ≥ 0` in substitutions per site, the Jukes–Cantor mismatch
probability is `3/4 · (1 - exp(-4d/3))` (§2.1.1). The formula extends to all real `d` and equals
`JukesCantor.pDiff 1 d i` for every initial base `i` (`jukesCantorP_eq_pDiff`). -/
noncomputable def jukesCantorP (d : ℝ) : ℝ := 3 / 4 * (1 - Real.exp (-(4 / 3) * d))

open MathlibExt.Biology.Phylogenetics

/-- At unit substitution rate the scalar formula agrees with the transition model for every
initial base `i`, even for the algebraic extension to negative branch lengths. -/
theorem jukesCantorP_eq_pDiff (d : ℝ) (i : Fin 4) : jukesCantorP d = JukesCantor.pDiff 1 d i := by
  rw [JukesCantor.pDiff_eq, jukesCantorP, show -(4 / 3) * d = -4 * 1 * d / 3 by ring]

/-- The unit-rate mismatch formula is strictly increasing in the branch length, even on its
algebraic extension to all real lengths. -/
theorem jukesCantorP_strictMono : StrictMono jukesCantorP := by
  intro d₁ d₂ h
  unfold jukesCantorP
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith)) 1) (by norm_num)

/-- The modeled fraction of length-`k` words shared across a branch of length `d ≥ 0`
is the `k`th power of the per-site matching probability; it is `1` for `k = 0`. -/
noncomputable def sharedFraction (k : ℕ) (d : ℝ) : ℝ := (1 - jukesCantorP d) ^ k

/-- For positive `k` and nonnegative tree distances `d₁ = AR`, `d₂ = BR`, `d₃ = AB`, equation (4)
returns one minus the `k`th root of twice the modeled mixture intersection fraction divided by
`3 - sharedFraction k d₃`. The triple overlap uses half the sum of tree distances. At `k = 0`
the exponent is zero and Lean's `rpow` is one, so the expression is zero, not a root estimate. -/
noncomputable def mixtureDist (k : ℕ) (d₁ d₂ d₃ : ℝ) : ℝ :=
  1 - (2 * (sharedFraction k d₁ + sharedFraction k d₂ - sharedFraction k ((d₁ + d₂ + d₃) / 2)) /
    (3 - sharedFraction k d₃)) ^ (1 / (k : ℝ))

@[deprecated MetaMathlibExt.OrderedJaccard.jaccardIndex (since := "2026-12-04")]
alias jaccardIndex := MetaMathlibExt.OrderedJaccard.jaccardIndex

/-- If `k > 0`, `0 ≤ δ ≤ 1`, and `J = (1-δ)^k / (2-(1-δ)^k)`, the estimator recovers `δ`,
including both endpoints. -/
theorem singleGenome_inversion {k : ℕ} (hk : 0 < k) {δ J : ℝ} (hδ : δ ∈ Set.Icc 0 1)
    (hJ : J = (1 - δ) ^ k / (2 - (1 - δ) ^ k)) : jaccardDistEstimator k J = δ := by
  have hx := sub_nonneg.mpr hδ.2
  have hc : (1 - δ) ^ k ≤ 1 := pow_le_one₀ hx (by linarith [hδ.1])
  have hd : 0 < 2 - (1 - δ) ^ k := by linarith
  have h : 2 * J / (1 + J) = (1 - δ) ^ k := by
    rw [hJ]
    field_simp
    ring
  rw [jaccardDistEstimator, h, one_div, Real.pow_rpow_inv_natCast hx hk.ne']
  ring

private theorem cast_union_add_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((A ∪ B).card : ℝ) + (A ∩ B).card = (A.card : ℝ) + B.card := by
  exact_mod_cast Finset.card_union_add_card_inter A B

/-- For any three finite sets, the intersection of the mixture with the reference has size
`|A ∩ R| + |B ∩ R| - |A ∩ B ∩ R|`, with subtraction in the reals. -/
theorem mixture_inter_card {α : Type*} [DecidableEq α] (A B R : Finset α) :
    (((A ∪ B) ∩ R).card : ℝ) = (A ∩ R).card + ((B ∩ R).card : ℝ) - (A ∩ B ∩ R).card := by
  have h := cast_union_add_inter (A ∩ R) (B ∩ R)
  have e : (A ∩ R) ∩ (B ∩ R) = A ∩ B ∩ R := by ext; simp
  rw [e] at h
  rw [Finset.union_inter_distrib_right]
  linarith

/-- For finite sets of common size `n`, the union size is `3n` minus the three pairwise
intersection sizes plus the triple intersection size. The subtractions are in `ℝ`, not `ℕ`. -/
theorem mixture_union_card {α : Type*} [DecidableEq α] (A B R : Finset α) {n : ℕ}
    (hA : A.card = n) (hB : B.card = n) (hR : R.card = n) :
    (((A ∪ B) ∪ R).card : ℝ) = 3 * n - (A ∩ B).card - (A ∩ R).card - (B ∩ R).card +
      (A ∩ B ∩ R).card := by
  have h := cast_union_add_inter A B
  have g := cast_union_add_inter (A ∪ B) R
  rw [hA, hB] at h
  rw [hR, mixture_inter_card] at g
  linarith

/-- For finite sets `A,B,R` of common size `n > 0`, twice the observed mixture similarity `J`
normalized by `1+J` is twice `|A ∩ R| + |B ∩ R| - |A ∩ B ∩ R|` divided by `3n - |A ∩ B|`. -/
theorem mixture_jaccard_identity {α : Type*} [DecidableEq α] (A B R : Finset α) {n : ℕ}
    (hn : 0 < n) (hA : A.card = n) (hB : B.card = n) (hR : R.card = n) :
    2 * MetaMathlibExt.OrderedJaccard.jaccardIndex (A ∪ B) R /
        (1 + MetaMathlibExt.OrderedJaccard.jaccardIndex (A ∪ B) R) =
      2 * ((A ∩ R).card + ((B ∩ R).card : ℝ) - (A ∩ B ∩ R).card) / (3 * n - (A ∩ B).card) := by
  have hu : 0 < (((A ∪ B) ∪ R).card : ℝ) := by
    exact_mod_cast (hn.trans_le (hR ▸ Finset.card_le_card
      (Finset.subset_union_right : R ⊆ (A ∪ B) ∪ R)))
  have h := cast_union_add_inter A B
  have g := cast_union_add_inter (A ∪ B) R
  rw [hA, hB] at h
  rw [hR] at g
  rw [← mixture_inter_card, show 3 * (n : ℝ) - (A ∩ B).card =
    (((A ∪ B) ∪ R).card : ℝ) + ((A ∪ B) ∩ R).card by linarith,
    MetaMathlibExt.OrderedJaccard.jaccardIndex]
  field_simp

/-- If three finite sets have common size `n > 0` and their `AR,BR,AB,ABR` counts are `n`
times the shared fractions at `d₁,d₂,d₃,(d₁+d₂+d₃)/2` respectively, their observed estimator
equals equation (4). Exactness is conditional on those four model substitutions. -/
theorem estimator_eq_mixtureDist {α : Type*} [DecidableEq α] (A B R : Finset α) {n k : ℕ}
    (hn : 0 < n) (hA : A.card = n) (hB : B.card = n) (hR : R.card = n) (d₁ d₂ d₃ : ℝ)
    (ha : ((A ∩ R).card : ℝ) = n * sharedFraction k d₁)
    (hb : ((B ∩ R).card : ℝ) = n * sharedFraction k d₂)
    (hc : ((A ∩ B).card : ℝ) = n * sharedFraction k d₃)
    (ht : ((A ∩ B ∩ R).card : ℝ) = n * sharedFraction k ((d₁ + d₂ + d₃) / 2)) :
    jaccardDistEstimator k (MetaMathlibExt.OrderedJaccard.jaccardIndex (A ∪ B) R) =
      mixtureDist k d₁ d₂ d₃ := by
  rw [jaccardDistEstimator, mixture_jaccard_identity A B R hn hA hB hR, ha, hb, hc, ht, mixtureDist]
  congr 2
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [show 3 * (n : ℝ) - n * sharedFraction k d₃ = n * (3 - sharedFraction k d₃) by ring,
    ← mul_add, ← mul_sub, mul_left_comm, mul_div_mul_left _ _ hn']

private theorem match_eq (d : ℝ) : 1 - jukesCantorP d = (1 + 3 * Real.exp (-(4/3) * d)) / 4 := by
  unfold jukesCantorP
  ring

private theorem mismatch_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ jukesCantorP d := by
  rw [jukesCantorP_eq_pDiff d 0]
  exact JukesCantor.pDiff_nonneg (by simpa using hd) 0

private theorem quarter_lt_match (d : ℝ) : 1 / 4 < 1 - jukesCantorP d := by
  rw [jukesCantorP_eq_pDiff d 0]
  linarith [JukesCantor.pDiff_lt_three_quarters 1 d 0]

private theorem match_pos (d : ℝ) : 0 < 1 - jukesCantorP d :=
  lt_trans (by norm_num) (quarter_lt_match d)

private theorem shared_anti (k : ℕ) : Antitone (sharedFraction k) := by
  intro d e h
  apply pow_le_pow_left₀ (match_pos _).le
  exact sub_le_sub_left (jukesCantorP_strictMono.monotone h) 1

private theorem shared_zero (k : ℕ) : sharedFraction k 0 = 1 := by
  simp [sharedFraction, jukesCantorP]

private theorem shared_le_one (k : ℕ) {d : ℝ} (hd : 0 ≤ d) : sharedFraction k d ≤ 1 :=
  (shared_anti k hd).trans_eq (shared_zero k)

private theorem shared_pos (k : ℕ) (d : ℝ) : 0 < sharedFraction k d := pow_pos (match_pos d) k

private theorem match_mul_lt {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (1 - jukesCantorP d) * (1 - jukesCantorP e) < 1 - jukesCantorP (d + e) := by
  simp only [match_eq, mul_add, Real.exp_add]
  have h (x : ℝ) (hx : 0 < x) : 0 < 1 - Real.exp (-(4/3) * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  nlinarith [mul_pos (h d hd) (h e he)]

private theorem shared_mul_lt {k : ℕ} (hk : 0 < k) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    sharedFraction k d * sharedFraction k e < sharedFraction k (d + e) := by
  unfold sharedFraction
  rw [← mul_pow]
  exact pow_lt_pow_left₀ (match_mul_lt hd he) (mul_nonneg (match_pos _).le (match_pos _).le) hk.ne'

private theorem shared_mul_le (k : ℕ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    sharedFraction k d * sharedFraction k e ≤ sharedFraction k (d + e) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp [shared_zero]
  rcases he.eq_or_lt with rfl | he
  · simp [shared_zero]
  cases k with
  | zero => simp [sharedFraction]
  | succ k => exact (shared_mul_lt (Nat.succ_pos _) hd he).le

/-- Raising `1 - mixtureDist` to the `k`th power recovers the ratio in (4) whenever `0 < k`,
`0 ≤ d₃` and `d₂ ≤ d₁+d₃`. For nonnegative tree distances `d₁,d₂,d₃` this is the modeled
matching fraction raised to the `k`th power. The identity does not require `0 ≤ d₁,d₂`. -/
theorem mixture_matching_pow {k : ℕ} (hk : 0 < k) {d₁ d₂ d₃ : ℝ} (h₃ : 0 ≤ d₃)
    (htri : d₂ ≤ d₁ + d₃) :
    (1 - mixtureDist k d₁ d₂ d₃) ^ k =
      2 * (sharedFraction k d₁ + sharedFraction k d₂ - sharedFraction k ((d₁+d₂+d₃)/2)) /
        (3 - sharedFraction k d₃) := by
  have ht := shared_anti k (show d₂ ≤ (d₁+d₂+d₃)/2 by linarith)
  have hp := shared_pos k d₁
  have hc := shared_le_one k h₃
  simp only [mixtureDist, sub_sub_cancel, one_div]
  exact Real.rpow_inv_natCast_pow (div_nonneg (by linarith) (by linarith)) hk.ne'

/-- Lower bound of Proposition 1. For `0 < k`, `0 ≤ d₃` and `d₂ ≤ d₁+d₃`, the scalar `h(d₁)`
is at least `1 - (3/2)^(1/k) (1-z)`, where `z = mixtureDist k d₁ d₂ d₃`. For nonnegative tree
distances this bounds the mismatch probability for either constituent, in particular the closer
one. The inequality also holds algebraically when `d₁` or `d₂` is negative. -/
theorem closer_lower_bound {k : ℕ} (hk : 0 < k) {d₁ d₂ d₃ : ℝ} (h₃ : 0 ≤ d₃)
    (htri : d₂ ≤ d₁ + d₃) :
    1 - (3 / 2 : ℝ) ^ (1 / (k : ℝ)) * (1 - mixtureDist k d₁ d₂ d₃) ≤ jukesCantorP d₁ := by
  let a := sharedFraction k d₁
  let b := sharedFraction k d₂
  let c := sharedFraction k d₃
  let t := sharedFraction k ((d₁+d₂+d₃)/2)
  let q := 2 * (a + b - t) / (3-c)
  have ht : t ≤ b := shared_anti k (show d₂ ≤ (d₁+d₂+d₃)/2 by linarith)
  have hden : 0 < 3-c := by linarith [shared_le_one k h₃]
  have ha : 0 ≤ a := (shared_pos k d₁).le
  have hc : 0 ≤ c := (shared_pos k d₃).le
  have hq : 0 ≤ q := div_nonneg (by linarith) hden.le
  have h : a ≤ 3 / 2 * q := by
    have h' : (2/3) * a ≤ q := (le_div_iff₀ hden).mpr (by nlinarith [mul_nonneg ha hc])
    linarith
  have hr := Real.rpow_le_rpow ha h (show 0 ≤ (1 : ℝ) / k by positivity)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3/2) hq] at hr
  change ((1 - jukesCantorP d₁) ^ k) ^ _ ≤ _ at hr
  rw [one_div, Real.pow_rpow_inv_natCast (match_pos _).le hk.ne'] at hr
  unfold mixtureDist
  change 1 - _ * (1 - (1 - q ^ _)) ≤ _
  simp only [one_div, sub_sub_cancel]
  linarith

/-- Equation (4) simplifies at `(0,d,d)` for every `k` and `d`. For `0 < k` and `0 ≤ d` this
is the distance to reference `A`: one minus the `k`th root of `2 / (3 - (1-h(d))^k)`
(Proposition 2). At `k = 0` Lean's totalized exponent is zero and `x ^ (0 : ℝ) = 1`;
there is no zeroth root. -/
theorem mixtureDist_known (k : ℕ) (d : ℝ) :
    mixtureDist k 0 d d = 1 - (2 / (3 - (1 - jukesCantorP d) ^ k)) ^ (1 / (k : ℝ)) := by
  simp [mixtureDist, show (d + d) / 2 = d by ring, sharedFraction, jukesCantorP]

/-- Strict form of Proposition 2, for references at positive distance from both constituents.
For `0 < k`, reference `A` has strictly smaller model distance than any such reference `R`.
The proof uses only `0 ≤ d₃ ≤ d₁+d₂` and `d₂ ≤ d₁+d₃` for the separation `d₃`. If every other
reference is at positive distance from both constituents, `A` is the unique minimizer. -/
theorem known_strict_min {k : ℕ} (hk : 0 < k) {d₁ d₂ d₃ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (h₃ : 0 ≤ d₃) (hs : d₃ ≤ d₁ + d₂) (ht : d₂ ≤ d₁ + d₃) :
    mixtureDist k 0 d₃ d₃ < mixtureDist k d₁ d₂ d₃ := by
  have hprod := (shared_mul_lt hk h₁ h₂).trans_le (shared_anti k
    (show (d₁+d₂+d₃)/2 ≤ d₁+d₂ by linarith))
  have hun : sharedFraction k d₁ + sharedFraction k d₂ - sharedFraction k ((d₁+d₂+d₃)/2) < 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (shared_le_one k h₁.le))
      (sub_nonneg.mpr (shared_le_one k h₂.le))]
  have hnon := shared_anti k (show d₂ ≤ (d₁+d₂+d₃)/2 by linarith)
  have hd : 0 < 3 - sharedFraction k d₃ := by linarith [shared_le_one k h₃]
  rw [mixtureDist_known, mixtureDist]
  apply sub_lt_sub_left
  exact Real.rpow_lt_rpow (div_nonneg (by linarith [shared_pos k d₁]) hd.le)
    ((div_lt_div_iff_of_pos_right hd).mpr (by linarith)) (by positivity)

private theorem shared_four_point (k : ℕ) {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    sharedFraction k (x+y) * sharedFraction k (x+z) ≤
      sharedFraction k x * sharedFraction k (x+y+z) := by
  unfold sharedFraction
  rw [← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (match_pos _).le (match_pos _).le)
  simp only [match_eq, mul_add, Real.exp_add]
  have h (v : ℝ) (hv : 0 ≤ v) : 0 ≤ 1 - Real.exp (-(4/3) * v) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  nlinarith [mul_nonneg (Real.exp_pos (-(4/3) * x)).le (mul_nonneg (h y hy) (h z hz))]

private theorem triple_sq (k : ℕ) {d e v : ℝ}
    (hd : d ≤ e + v) (he : e ≤ d + v) (hv : v ≤ d + e) :
    sharedFraction k d * sharedFraction k e * sharedFraction k v ≤
      sharedFraction k ((d+e+v)/2) ^ 2 := by
  let x := (d+e-v)/2
  let y := (d+v-e)/2
  let z := (e+v-d)/2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have h := shared_four_point (x := x) k hy hz
  have g := shared_mul_le k hx (add_nonneg hy hz)
  have h₁ : x+y = d := by dsimp [x,y]; ring
  have h₂ : x+z = e := by dsimp [x,z]; ring
  have h₃ : y+z = v := by dsimp [y,z]; ring
  have h₄ : x+y+z = (d+e+v)/2 := by dsimp [x,y,z]; ring
  rw [h₄,h₁,h₂] at h
  rw [← add_assoc, h₄, h₃] at g
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h (shared_pos k v).le
    _ = (sharedFraction k x * sharedFraction k v) * sharedFraction k ((d+e+v)/2) := by ring
    _ ≤ _ := by simpa [sq] using mul_le_mul_of_nonneg_right g (shared_pos k _).le

private theorem upper_algebra {a b c t : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : 0 ≤ b) (hba : b ≤ a)
    (hc : c ∈ Set.Icc 0 1) (ht : 0 ≤ t) (hp : a * b ≤ c) (hq : a * b * c ≤ t ^ 2) :
    (a+b-t)/(3-c) ≤ (2*a-a^2)/(3-a^2) := by
  have ha2 : a^2 ≤ 1 := pow_le_one₀ ha.1 ha.2
  have hd : 0 < 3-a^2 := by linarith
  have hd' : 0 < 3-c := by linarith [hc.2]
  have hn : 0 ≤ 2*a-a^2 := by nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]
  by_cases h : c ≤ a^2
  · have hab : a*b ≤ t := (sq_le_sq₀ (mul_nonneg ha.1 hb) ht).mp (by
      nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg ha.1 hb)])
    have hi : a+b-t ≤ 2*a-a^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr ha.2)]
    exact (div_le_div_of_nonneg_right hi hd'.le).trans
      (div_le_div_of_nonneg_left hn hd (by linarith))
  · let r := Real.sqrt c
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2 = c := Real.sq_sqrt hc.1
    have har : a ≤ r := (sq_le_sq₀ ha.1 hr).mp (by linarith)
    have hr1 : r ≤ 1 := (sq_le_sq₀ hr (by norm_num : (0:ℝ) ≤ 1)).mp (by linarith [hc.2])
    have hbt : b*r ≤ t := (sq_le_sq₀ (mul_nonneg hb hr) ht).mp (by
      rw [mul_pow, hr2]; nlinarith [mul_nonneg (mul_nonneg hb hc.1) (sub_nonneg.mpr hba)])
    have hi : a+b-t ≤ a*(2-r) := by nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hr1)]
    apply (div_le_div_of_nonneg_right hi hd'.le).trans
    apply (div_le_div_iff₀ hd' hd).mpr
    rw [← hr2]
    have hf : 0 ≤ 3-2*(r+a)+r*a := by
      nlinarith [ha.2, hr1, mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr ha.2)]
    nlinarith [mul_nonneg ha.1 (mul_nonneg (sub_nonneg.mpr har) hf)]

/-- The upper-bound curve of Proposition 1 at a proposed mismatch fraction `u` is
`(4(1-u)^k - 2(1-2u)^k)/(3-(1-2u)^k)`. The denominator is positive on `[0,1]`. -/
noncomputable def upperCurve (k : ℕ) (u : ℝ) : ℝ :=
  (4 * (1 - u) ^ k - 2 * (1 - 2 * u) ^ k) / (3 - (1 - 2 * u) ^ k)

private theorem mismatch_small {d : ℝ} (hd : d ≤ 1) : jukesCantorP d < 9 / 16 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := 1/24) (by norm_num) (by norm_num)
  have h' := pow_le_pow_left₀ (Real.exp_pos _).le h 32
  rw [← Real.exp_nat_mul] at h'
  norm_num at h'
  have h₄ : Real.exp (4/3) < 4 := by linarith
  have he := (Real.exp_le_exp.mpr (show (4/3) * d ≤ 4/3 by linarith)).trans_lt h₄
  have hp := one_div_lt_one_div_of_lt (Real.exp_pos _) he
  unfold jukesCantorP
  rw [neg_mul, Real.exp_neg, ← one_div]
  linarith

private theorem model_le_curve {k : ℕ} (hk : 0 < k) {d e v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hde : d ≤ e) (he : e ≤ d + v) (hve : v ≤ d + e) (hper : d + e + v ≤ 2) :
    (1 - mixtureDist k d e v) ^ k ≤ upperCurve k (jukesCantorP d) := by
  let p := jukesCantorP d
  let a := sharedFraction k d
  let b := sharedFraction k e
  let c := sharedFraction k v
  let t := sharedFraction k ((d + e + v) / 2)
  let w := (1 - 2 * p) ^ k
  have he₀ := hd.trans hde
  have ha : a ∈ Set.Icc 0 1 := ⟨(shared_pos _ _).le, shared_le_one _ hd⟩
  have h := upper_algebra ha (shared_pos k e).le (shared_anti k hde)
    (c := c) (t := t) ⟨(shared_pos _ _).le, shared_le_one _ hv⟩ (shared_pos _ _).le
    ((shared_mul_le k hd he₀).trans (shared_anti k hve)) (triple_sq k (by linarith) he hve)
  have hp : p < 17 / 30 := by linarith [mismatch_small (show d ≤ 1 by linarith)]
  have hpp : |1 - 2*p| ≤ (1-p)^2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (p - 17/30)],
    by nlinarith [sq_nonneg p]⟩
  have hw : w ≤ a^2 := by
    calc
      w ≤ |(1-2*p)^k| := le_abs_self _
      _ = |1-2*p|^k := abs_pow _ _
      _ ≤ ((1-p)^2)^k := pow_le_pow_left₀ (abs_nonneg _) hpp k
      _ = a^2 := by change (_ ^ 2)^k = (_ ^ k)^2; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have ha₂ : a^2 ≤ 1 := pow_le_one₀ ha.1 ha.2
  have hfrac : (2*a-a^2)/(3-a^2) ≤ (2*a-w)/(3-w) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 3-2*a by linarith [ha.2])]
  rw [mixture_matching_pow hk hv he]
  change 2*(a+b-t)/(3-c) ≤ (4*a-2*w)/(3-w)
  rw [show 4*a-2*w = 2*(2*a-w) by ring, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans hfrac) (by norm_num)

private theorem curve_den (k : ℕ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) : 0 < 3 - (1 - 2*u)^k := by
  have h : |1 - 2*u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h' := pow_le_one₀ (n := k) (abs_nonneg _) h
  rw [← abs_pow] at h'
  linarith [le_abs_self ((1-2*u)^k)]

private theorem curve_strict {k : ℕ} (hk : 0 < k) :
    StrictAntiOn (upperCurve k) (Set.Icc 0 (2 / 3)) := by
  intro x hx y hy hxy
  let A := (1-x)^k
  let B := (1-y)^k
  let W := (1-2*x)^k
  let V := (1-2*y)^k
  have hx' : x ∈ Set.Icc 0 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hy' : y ∈ Set.Icc 0 1 := ⟨hy.1, by linarith [hy.2]⟩
  have absb (u : ℝ) (hu : u ∈ Set.Icc 0 (2/3)) : |1-2*u| ≤ 1-u :=
    abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hs : (∑ i ∈ Finset.range k, (1-2*x)^i * (1-2*y)^(k-1-i)) ≤
      ∑ i ∈ Finset.range k, (1-x)^i * (1-y)^(k-1-i) := by
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ _ := le_abs_self _
      _ = _ := by rw [abs_mul, abs_pow, abs_pow]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (absb _ hx) _)
        (pow_le_pow_left₀ (abs_nonneg _) (absb _ hy) _) (by positivity)
        (pow_nonneg (sub_nonneg.mpr hx'.2) _)
  have hdiff : W-V ≤ 2*(A-B) := by
    have g := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*(y-x) by linarith)
    rw [show 2*(y-x) = (1-2*x)-(1-2*y) by ring, geom_sum₂_mul] at g
    rw [show (1-2*x)-(1-2*y) = 2*((1-x)-(1-y)) by ring, mul_left_comm _ 2,
      geom_sum₂_mul] at g
    exact g
  have hAB : 0 < A-B := sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr hy'.2) hk.ne')
  have hBpos : 0 < B := pow_pos (by linarith [hy.2] : 0 < 1-y) k
  have hB₁ : B ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hy'.2) (by linarith [hy.1])
  have hBV : V ≤ B := (le_abs_self _).trans (by
    change |(1-2*y)^k| ≤ (1-y)^k; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (absb _ hy) _)
  change (4*B-2*V)/(3-V) < (4*A-2*W)/(3-W)
  apply (div_lt_div_iff₀ (curve_den k hy') (curve_den k hx')).mpr
  have h₁ := mul_le_mul_of_nonneg_right hdiff (show 0 ≤ 6-4*B by linarith)
  have h₂ := mul_pos hAB (show 0 < 2*B-V by linarith)
  nlinarith

private theorem exp_quarter {x : ℝ} (hx : x ≤ 1) : 1/4 ≤ Real.exp (-(4/3) * x) := by
  have h := mismatch_small hx
  unfold jukesCantorP at h
  linarith

private theorem floor_gain (k : ℕ) {x m : ℝ} (hx : x ≤ m) (hm : m ≤ 1) :
    sharedFraction k m * (1 - sharedFraction k (m-x)) ≤
      2 * (sharedFraction k x - sharedFraction k m) := by
  let E (s : ℝ) := Real.exp (-(4/3)*s)
  let X := 1 - jukesCantorP x
  let T := 1 - jukesCantorP m
  let U := 1 - jukesCantorP (m-x)
  have hE : E m = E x * E (m-x) := by
    dsimp [E]; rw [← Real.exp_add]; congr 1; ring
  have hs : E (m-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hX : X = (1+3*E x)/4 := match_eq x
  have hT : T = (1+3*E m)/4 := match_eq m
  have hU : U = (1+3*E (m-x))/4 := match_eq (m-x)
  have hxm : E m ≤ E x := Real.exp_le_exp.mpr (by linarith)
  have hxl : 1/4 ≤ E x := exp_quarter (hx.trans hm)
  have hcoef : T ≤ 2*E x := by linarith
  have hg : T*(1-U) ≤ 2*(X-T) := by
    have g := mul_nonneg (sub_nonneg.mpr hcoef) (sub_nonneg.mpr hs)
    rw [hX, hU, hT, hE] at *
    nlinarith only [g]
  have hTp : 0 < T := match_pos _
  have hU₁ : U ≤ 1 := by linarith
  have hU₀ : 0 ≤ U := (match_pos _).le
  have h₂ : (k:ℝ) * (1-U) ≤ 2*((X/T)^k-1) := by
    have h₁ : 1-U ≤ 2*(X/T-1) := by
      apply (mul_le_mul_iff_left₀ hTp).mp
      nlinarith only [hg, div_mul_cancel₀ X hTp.ne']
    have hpow := one_add_mul_sub_le_pow (a := X/T) (by
      linarith [div_pos (show 0 < X from match_pos _) hTp]) k
    nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) k)]
  have h₃ := one_add_mul_sub_le_pow (a := U) (by linarith) k
  have h₄ : (1-U^k) ≤ 2*((X/T)^k-1) := by linarith
  have h₅ := mul_le_mul_of_nonneg_left h₄ (pow_nonneg hTp.le k)
  rw [div_pow] at h₅
  change T^k * (1-U^k) ≤ 2*(X^k-T^k)
  nlinarith only [h₅, div_mul_cancel₀ (X^k) (pow_pos hTp k).ne']

private theorem model_floor {k : ℕ} (hk : 0 < k) {d e v : ℝ} (hv : 0 ≤ v)
    (hde : d ≤ e) (he : e ≤ d + v) (hper : d + e + v ≤ 2) :
    (7 / 16 : ℝ) ^ k ≤ (1 - mixtureDist k d e v) ^ k := by
  let m := (d+e+v)/2
  have hm : m ≤ 1 := by dsimp [m]; linarith
  have hd : d ≤ m := by dsimp [m]; linarith
  have he' : e ≤ m := by dsimp [m]; linarith
  have ht : (7/16 : ℝ)^k ≤ sharedFraction k m :=
    pow_le_pow_left₀ (by norm_num) (by linarith [mismatch_small hm]) k
  have h₁ := floor_gain k hd hm
  have h₂ := floor_gain k he' hm
  have hp := shared_mul_le k (sub_nonneg.mpr hd) (sub_nonneg.mpr he')
  rw [show m-d+(m-e) = v by dsimp [m]; ring] at hp
  have h₃ := mul_nonneg (sub_nonneg.mpr (shared_le_one k (sub_nonneg.mpr hd)))
    (sub_nonneg.mpr (shared_le_one k (sub_nonneg.mpr he')))
  have h₄ : 1-sharedFraction k v ≤ (1-sharedFraction k (m-d)) + (1-sharedFraction k (m-e)) := by
    linarith only [hp, h₃]
  rw [mixture_matching_pow hk hv he]
  refine ht.trans ((le_div_iff₀ (show 0 < 3 - sharedFraction k v by
    linarith [shared_le_one k hv])).mpr ?_)
  change _ ≤ 2*(sharedFraction k d + sharedFraction k e - sharedFraction k m)
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h₄ (shared_pos k m).le]

private theorem curve_endpoint {k : ℕ} (hk : 2 ≤ k) :
    upperCurve k (2 / 3) ≤ (7 / 16 : ℝ) ^ k := by
  let s := (1 / 3 : ℝ)^k
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold upperCurve
  rw [show (1:ℝ)-2/3 = 1/3 by norm_num, show (1:ℝ)-2*(2/3) = -(1/3) by norm_num]
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_pow]
    change (4*s-2*s)/(3-s) ≤ _
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : 0 ≤ (1/3:ℝ)) (by norm_num : (1/3:ℝ) ≤ 7/16) k)
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
  · rw [h.neg_pow]
    have h₃ : 3 ≤ k := by obtain ⟨j,hj⟩ := h; omega
    have hr := pow_le_pow_right₀ (by norm_num : 1 ≤ (21/16:ℝ)) h₃
    have hl : 2 ≤ (21/16:ℝ)^k := by norm_num at hr; linarith
    have hg := mul_le_mul_of_nonneg_right hl hs
    change (4*s-2*(-s))/(3-(-s)) ≤ _
    apply le_trans _ (show 2*s ≤ (7/16:ℝ)^k by
      dsimp [s] at hg; rw [← mul_pow] at hg; convert hg using 1; norm_num)
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [sq_nonneg s]

/-- Proposition 1 (upper bound). Suppose `k > 0`, `d₁,d₃ ≥ 0`, `d₁ ≤ d₂`,
`d₂ ≤ d₁+d₃`, `d₃ ≤ d₁+d₂`, and `d₁+d₂+d₃ ≤ 2`. With `z` from equation (4), every nonnegative
root `u` of `upperCurve k u = (1-z)^k` bounds the closer mismatch probability `h(d₁)` above.
The remaining tree triangle and nonnegativity of `d₂` follow from the stated order. -/
theorem closer_upper_bound {k : ℕ} (hk : 0 < k) {d₁ d₂ d₃ u : ℝ} (h₁ : 0 ≤ d₁) (h₃ : 0 ≤ d₃)
    (h₁₂ : d₁ ≤ d₂) (ht₂ : d₂ ≤ d₁ + d₃) (ht₃ : d₃ ≤ d₁ + d₂)
    (hper : d₁ + d₂ + d₃ ≤ 2) (hu : 0 ≤ u)
    (hr : upperCurve k u = (1 - mixtureDist k d₁ d₂ d₃) ^ k) : jukesCantorP d₁ ≤ u := by
  have hp := mismatch_small (show d₁ ≤ 1 by linarith)
  have h₀ := mismatch_nonneg h₁
  by_contra! hn
  have h' := curve_strict hk (show u ∈ Set.Icc 0 (2/3) from ⟨hu, by linarith⟩)
    (show jukesCantorP d₁ ∈ Set.Icc 0 (2/3) from ⟨h₀, by linarith⟩) hn
  linarith [model_le_curve hk h₁ h₃ h₁₂ ht₂ ht₃ hper]

/-- For `k > 0`, `d₁, d₃ ≥ 0`, `d₁ ≤ d₂`, `d₂ ≤ d₁ + d₃`, `d₃ ≤ d₁ + d₂`, and `d₁ + d₂ + d₃ ≤ 2`,
the upper-bound equation `upperCurve k u = (1 - mixtureDist k d₁ d₂ d₃) ^ k` has a root `u` at
least `h(d₁)`. For `k ≥ 2` it lies in `[h(d₁), 2/3]`; for `k = 1` it lies in `[h(d₁), 2]`. In
particular a root below `1/2` is not assumed. -/
theorem exists_upper_bound {k : ℕ} (hk : 0 < k) {d₁ d₂ d₃ : ℝ} (h₁ : 0 ≤ d₁) (h₃ : 0 ≤ d₃)
    (h₁₂ : d₁ ≤ d₂) (ht₂ : d₂ ≤ d₁ + d₃) (ht₃ : d₃ ≤ d₁ + d₂) (hper : d₁ + d₂ + d₃ ≤ 2) :
    ∃ u ∈ Set.Icc (jukesCantorP d₁) (if k = 1 then 2 else 2/3),
      upperCurve k u = (1 - mixtureDist k d₁ d₂ d₃) ^ k := by
  let p := jukesCantorP d₁
  let b : ℝ := if k = 1 then 2 else 2/3
  have hp := mismatch_small (show d₁ ≤ 1 by linarith)
  have hn : 0 ≤ p := mismatch_nonneg h₁
  have hpb : p ≤ b := by dsimp [p,b]; split <;> linarith
  have hfloor := model_floor hk h₃ h₁₂ ht₂ hper
  have hbot : upperCurve k b ≤ (1 - mixtureDist k d₁ d₂ d₃)^k := by
    by_cases h : k = 1
    · subst k; simp [b, upperCurve] at *; linarith
    · simpa [b,h] using (curve_endpoint (by omega : 2 ≤ k)).trans hfloor
  have hc : ContinuousOn (upperCurve k) (Set.Icc p b) := by
    unfold upperCurve
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro u hu
    have hu₀ := hn.trans hu.1
    by_cases h : k = 1
    · subst k; simp; linarith
    · have hu' : u ≤ 2 / 3 := by simpa [b, h] using hu.2
      exact (curve_den k ⟨hu₀, by linarith⟩).ne'
  exact intermediate_value_Icc' hpb hc ⟨hbot, model_le_curve hk h₁ h₃ h₁₂ ht₂ ht₃ hper⟩

/-- For any `k,d,e,v` the simplified mixture distance is unchanged by exchanging the
constituents, that is, by interchanging `d` and `e`. -/
theorem mixtureDist_comm (k : ℕ) (d e v : ℝ) : mixtureDist k d e v = mixtureDist k e d v := by
  unfold mixtureDist
  rw [add_comm d e, add_comm (sharedFraction k d) (sharedFraction k e)]

/-- Corollary 3 and the uniform cap stated after it: for separation `v ≥ 0`, both constituent
references give the same score, at most `1 - (2/(3-(1/4)^k))^(1/k)` independently of `v`. With
`known_strict_min`, both come strictly before every positive-distance nonconstituent for `k > 0`.
The equality and numerical bound themselves also hold for `k = 0`. -/
theorem both_known_bound (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    mixtureDist k v 0 v = mixtureDist k 0 v v ∧
      mixtureDist k 0 v v ≤ 1 - (2 / (3 - (1 / 4 : ℝ) ^ k)) ^ (1 / (k : ℝ)) := by
  refine ⟨mixtureDist_comm _ _ _ _, ?_⟩
  rw [mixtureDist_known]
  change 1 - (2 / (3 - sharedFraction k v)) ^ _ ≤ _
  have h : (1/4:ℝ)^k ≤ sharedFraction k v :=
    pow_le_pow_left₀ (by norm_num) (quarter_lt_match v).le k
  have hd : 0 < 3 - sharedFraction k v := by linarith [shared_le_one k hv]
  apply sub_le_sub_left
  exact Real.rpow_le_rpow (div_nonneg (by norm_num) (by linarith))
    (div_le_div_of_nonneg_left (by norm_num) hd (by linarith)) (by positivity)

/-- For an observed finite mixture of sets of common size `n > 0`, if `k > 0`, `δ ∈ [0,1]` and
`|A ∩ R| = n(1-δ)^k`, then `1 - (3/2)^(1/k)(1-z) ≤ δ`, with `z` the observed mixture estimator.
No modeled triple count or assumption on the other constituent's distance is needed. -/
theorem observed_lower_bound {α : Type*} [DecidableEq α] (A B R : Finset α) {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hA : A.card = n) (hB : B.card = n) (hR : R.card = n)
    {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) (ha : ((A ∩ R).card : ℝ) = n * (1 - δ) ^ k) :
    1 - (3/2 : ℝ) ^ (1 / (k : ℝ)) *
      (1 - jaccardDistEstimator k (MetaMathlibExt.OrderedJaccard.jaccardIndex (A ∪ B) R)) ≤ δ := by
  have h₁ : ((A ∩ B ∩ R).card : ℝ) ≤ (B ∩ R).card := by
    exact_mod_cast Finset.card_le_card (show A ∩ B ∩ R ⊆ B ∩ R by
      rw [Finset.inter_assoc]; exact Finset.inter_subset_right)
  have h₂ : ((A ∩ B).card : ℝ) ≤ n := by
    rw [← hA]; exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : A ∩ B ⊆ A)
  have hp : 0 ≤ (1-δ)^k := pow_nonneg (sub_nonneg.mpr hδ.2) _
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let q := 2 * ((A ∩ R).card + ((B ∩ R).card : ℝ) - (A ∩ B ∩ R).card) / (3*n - (A ∩ B).card)
  have hc : 0 ≤ ((A ∩ B).card : ℝ) := by positivity
  have hd : 0 < 3 * (n:ℝ) - (A ∩ B).card := by linarith
  have hl : (2/3)*(1-δ)^k ≤ q := (le_div_iff₀ hd).mpr (by nlinarith [mul_nonneg hp hc])
  have hq : 0 ≤ q := by linarith
  have h := Real.rpow_le_rpow hp (show (1-δ)^k ≤ 3/2*q by linarith)
    (show 0 ≤ (1:ℝ)/k by positivity)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/2) hq, one_div,
    Real.pow_rpow_inv_natCast (sub_nonneg.mpr hδ.2) hk.ne'] at h
  rw [jaccardDistEstimator, mixture_jaccard_identity A B R hn hA hB hR, sub_sub_cancel, one_div]
  change 1 - _ * q ^ _ ≤ δ
  linarith

end Domains.Biology.Phylogenetics.TwoGenomeMixtureJaccard
