/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.TFAE
public import MathlibExt.Combinatorics.RelativePositionBinaryWordsPrimitiveFixedPointMeanValues
-- Use the frequency estimate before the infinite-occurrence hypothesis is available.
import all MathlibExt.Combinatorics.RelativePositionBinaryWordsPrimitiveFixedPointMeanValues
import MathlibExt.Combinatorics.Words.RelativePositionFrequency
import MathlibExt.Data.Set.Density
import Mathlib.Tactic.TFAE
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius

/-!
# Detecting a Pisa eigenvector from a binary fixed point

Primitivity supplies a positive normalized eigenvector $(u,1)$, and hence positive frequencies
for both letters. Compare the resulting limits with the proposed values at the positive root
of $t^2-jt-m=0$. In the criterion relating the two slopes, it is positivity that singles out
this root. See [Coons, Ramsey and Strungaru, Proposition 62,
pp. 29–30](https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=29).
-/

namespace MetaMathlibExt.PisaCriteria

open Filter Topology

private abbrev incidence (ϱ : Bool → List Bool) : Matrix (Fin 2) (Fin 2) ℕ :=
  !![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false, (ϱ false).count false]

-- Normalize a positive Perron vector by its second coordinate.
private lemma normalized_perron (A : Matrix (Fin 2) (Fin 2) ℕ)
    (hp : ∃ p, ∀ i j, 0 < (A ^ p) i j) :
    ∃ u : ℝ, 0 < u ∧ ∃ c : ℝ, (A.map (Nat.cast : ℕ → ℝ)).mulVec ![u, 1] = c • ![u, 1] := by
  let B := A.map (Nat.castRingHom ℝ)
  obtain ⟨p, hp⟩ := hp
  have prim : B.IsPrimitive := by
    refine ⟨fun i j => Nat.cast_nonneg _, p, ?_, fun i j => ?_⟩
    · by_contra! h
      have h0 : p = 0 := by omega
      simpa [h0] using hp 0 1
    · dsimp only [B]; rw [← Matrix.map_pow]; exact Nat.cast_pos.mpr (hp i j)
  obtain ⟨c, v, _, hv, eig, _⟩ := prim.isIrreducible.perron_frobenius
  refine ⟨v 0 / v 1, div_pos (hv _) (hv _), c, ?_⟩
  have norm : ![v 0 / v 1, 1] = (v 1)⁻¹ • v := by
    ext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm, (hv 1).ne']
  change B.mulVec _ = _
  rw [norm, Matrix.mulVec_smul, eig, smul_comm]

private lemma frequent_letter {w : ℕ → Bool} {α : Bool} {d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun n : ℕ => (letterCount w α n : ℝ) / n) atTop (𝓝 d)) :
    {i | w i = α}.Infinite := by
  apply Nat.infinite_of_hasDensity_pos _ hd.ne'
  rw [Set.hasDensity_nat_iff]
  apply h.congr; intro n
  simp only [letterCount, ← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_range]
  rw [Set.inter_comm]; rfl

private lemma fixed_data (ϱ : Bool → List Bool)
    (hp : ∃ p, ∀ i j, 0 < (incidence ϱ ^ p) i j) {w : ℕ → Bool}
    (hf : IsSubstitutionImage ϱ w w) : BothLettersInfinite w ∧
      ∃ u : ℝ, 0 < u ∧ ∃ c : ℝ, ((incidence ϱ).map (Nat.cast : ℕ → ℝ)).mulVec ![u, 1] =
        c • ![u, 1] := by
  obtain ⟨hb, hg, htr⟩ := primitive_entries _ _ _ _ hp
  obtain ⟨u, hu, c, eig⟩ := normalized_perron _ hp
  have hfa := fixed_point_frequency ϱ (c := c) hu hb hg htr
    (by simpa [incidence, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun eig 0)
    (by simpa [incidence, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun eig 1) hf
  have hcomp : ∀ᶠ n : ℕ in atTop, (1 : ℝ) - (letterCount w true n : ℝ) / n =
      (letterCount w false n : ℝ) / n := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have h : (letterCount w true n : ℝ) + letterCount w false n = n := by
      exact_mod_cast letterCount_true_add_false w n
    field_simp; linarith
  have hfb := ((tendsto_const_nhds (x := (1 : ℝ))).sub hfa).congr' hcomp
  have hlt : u / (u + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨⟨frequent_letter (by positivity) hfa, frequent_letter (sub_pos.mpr hlt) hfb⟩,
    u, hu, c, eig⟩

private lemma limit_iff {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) (b : ℝ) :
    Tendsto f atTop (𝓝 b) ↔ a = b := ⟨tendsto_nhds_unique h, fun e => e ▸ h⟩

private lemma gap_inj {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    u - 1 / u = t - 1 / t ↔ u = t := by
  refine ⟨fun h => ?_, fun e => e ▸ rfl⟩
  field_simp at h
  have eq : (u - t) * (u * t + 1) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))

-- Eliminate the unspecified position slope. Its quadratic has only one positive root.
private lemma slope_iff {u t j m : ℝ} (hu : 0 < u) (ht : 0 < t) (hm : 0 < m)
    (ht2 : t ^ 2 = j * t + m) :
    u - 1 / u = (m - 1) * (1 + 1 / u) + (j + 1 - m) ↔ u = t := by
  have htj : j < t := by
    by_contra! hn; nlinarith [mul_le_mul_of_nonneg_right hn ht.le]
  constructor
  · intro h; field_simp at h
    have eq : (u - t) * (u + t - j) = 0 := by linear_combination h - ht2
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by linarith))
  · rintro rfl; field_simp; nlinarith

end MetaMathlibExt.PisaCriteria

namespace MetaMathlibExt

open Filter Topology PisaCriteria in
/-- **Frequency and position criteria for an eigenvector of a primitive substitution.** Let
$j \ge 1$ and $m \ge 1$ be natural numbers with $m \ne j + 1$, and let
$\tau = (j + \sqrt{j^2 + 4m})/2$. Let
$\varrho$ be a substitution on the letters $a, b$ with substitution matrix $M$, where
$M_{11} = |\varrho(a)|_a$, $M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and
$M_{22} = |\varrho(b)|_b$ ($|v|_x$ is the number of letters $x$ in $v$). Suppose $\varrho$ is
primitive (some power of $M$ has all entries positive), and let $w$ be a one-sided fixed point
of $\varrho$ (so $\varrho(w) = w$). Let $N_a(n)$ and $N_b(n)$ be the numbers of letters $a$ and
$b$ among the first $n$ letters of $w$, let $p_a(n)$ and $p_b(n)$ be the positions (counted from
$0$) of the $n$-th $a$ and the $n$-th $b$ in $w$, and let $r(n) = p_b(n) - p_a(n)$. Then the
following are equivalent, all limits taken as $n \to \infty$:
(i) $N_a(n)/n \to (\tau - m)/(j + 1 - m)$;
(ii) $N_b(n)/n \to (j + 1 - \tau)/(j + 1 - m)$;
(iii) $p_a(n)/n \to 1 + (\tau - j)/m$;
(iv) $p_b(n)/n \to \tau + 1$;
(v) $r(n)/n \to ((m - 1)\tau + j)/m$;
(vi) $p_a(n)/n$ converges to some real number $q$ and $r(n)/n \to (m - 1)q + j + 1 - m$;
(vii) $(\tau, 1)^T$ is an eigenvector of $M$.

The hypothesis $m \ne j + 1$ is added to the paper's statement: for $m = j + 1$ one has
$\tau = j + 1 = m$, so (i) and (ii) read $0/0$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 62
(`jis-2025-25.1.5-prop-62`). -/
public theorem pisa_frequency_tfae (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) (hjm : m ≠ j + 1)
    (ϱ : Bool → List Bool) (hprim : ∃ p, ∀ i j, 0 <
        ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hfix : IsSubstitutionImage ϱ w w) :
    let τ : ℝ := (j + Real.sqrt (j ^ 2 + 4 * m)) / 2
    [Tendsto (fun n : ℕ => (letterCount w true n : ℝ) / n) atTop (𝓝 ((τ - m) / (j + 1 - m))),
      Tendsto (fun n : ℕ => (letterCount w false n : ℝ) / n) atTop (𝓝 ((j + 1 - τ) / (j + 1 - m))),
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 + (τ - j) / m)),
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (τ + 1)),
      Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (((m - 1) * τ + j) / m)),
      ∃ q : ℝ, Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 q) ∧
        Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 ((m - 1) * q + (j + 1 - m))),
      ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
          (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![τ,
          1] = c • ![τ, 1]].TFAE := by
  intro τ
  obtain ⟨hw, u, hu, c, heig⟩ := fixed_data ϱ hprim hfix
  obtain ⟨hA, hB, hP, hQ, hD, _⟩ := primitive_fixed_point_mean_values ϱ hprim hu heig hw hfix
  have ht : 0 < τ := by dsimp [τ]; positivity
  have ht2 : τ ^ 2 = (j : ℝ) * τ + m := by
    dsimp only [τ]; linear_combination Real.sq_sqrt (show 0 ≤ (j : ℝ) ^ 2 + 4 * m by positivity) / 4
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn : (j : ℝ) + 1 - m ≠ 0 := by
    apply sub_ne_zero.mpr; exact_mod_cast Ne.symm hjm
  have a : (τ - m) / ((j : ℝ) + 1 - m) = τ / (τ + 1) := by field_simp; nlinarith
  have b : ((j : ℝ) + 1 - τ) / (j + 1 - m) = 1 / (τ + 1) := by field_simp; nlinarith
  have p : 1 + (τ - j) / m = 1 + 1 / τ := by field_simp; nlinarith
  have d : (((m : ℝ) - 1) * τ + j) / m = τ - 1 / τ := by field_simp; nlinarith
  rw [a, b, p, d]
  have fa : u / (u + 1) = τ / (τ + 1) ↔ u = τ := by
    constructor
    · intro h; field_simp at h; linarith
    · rintro rfl; rfl
  have fb : 1 / (u + 1) = 1 / (τ + 1) ↔ u = τ := by simp [one_div]
  have fp : 1 + 1 / u = 1 + 1 / τ ↔ u = τ := by simp [one_div]
  have fq : u + 1 = τ + 1 ↔ u = τ := by simp
  have e6 : (∃ v : ℝ, Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop
        (𝓝 (((m : ℝ) - 1) * v + (j + 1 - m)))) ↔ u = τ := by
    constructor
    · rintro ⟨v, hv, hrel⟩
      rw [← tendsto_nhds_unique hP hv] at hrel
      exact (slope_iff hu ht hm' ht2).mp (tendsto_nhds_unique hD hrel)
    · intro eq
      exact ⟨_, hP, (limit_iff hD _).mpr ((slope_iff hu ht hm' ht2).mpr eq)⟩
  have eig : (∃ c : ℝ, ((incidence ϱ).map (Nat.cast : ℕ → ℝ)).mulVec ![τ, 1] = c • ![τ, 1]) ↔
      u = τ := by
    constructor
    · rintro ⟨v, hv⟩
      exact fq.mp (tendsto_nhds_unique hQ
        (primitive_fixed_point_mean_values ϱ hprim ht hv hw hfix).2.2.2.1)
    · rintro rfl; exact ⟨c, heig⟩
  rw [e6, eig]
  simp only [limit_iff hA, limit_iff hB, limit_iff hP, limit_iff hQ, limit_iff hD, fa, fb, fp, fq,
    gap_inj hu ht]
  tfae_finish

end MetaMathlibExt
