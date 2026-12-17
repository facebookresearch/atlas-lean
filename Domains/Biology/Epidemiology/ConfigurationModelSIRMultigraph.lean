/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRParams

/-!
# Small outbreaks below threshold on the configuration multigraph

The deterministic bounds at the stopping index `J = selJ X₀ θ` (`bounds_at_selJ`), and the
assembly of the proof for the configuration multigraph (`tendsto_epidemicProb_false_of_R0_le_one`,
the case `simple = false` of `tendsto_epidemicProb_large_of_R0_le_one`). Janson, Luczak and
Windridge state Theorem 2.9 under (G1) (arXiv:1308.5493v3, p. 8) and add in the sentence after it
(p. 9) that the same result holds without (G1); this case uses no (G1).

The proof differs from theirs: it works with the discrete jump chain of the annealed exploration
instead of continuous-time martingales. The order of choices is explicit. Given `ε > 0`, first
`θ ∈ (0, 1)`, a truncation `K` and `δ > 0` are fixed by `exists_params`, from the limit law `p`
and `h_I(θ) < 0` only, so none of them depends on `n`. With the deviation `a = δ n`, the
threshold `c = ε n` and the stopping index `J_n = selJ X₀ θ` (the first number of firings with
`π₁(J) ≤ θ`), the fixed-size bound of `stopFinal_bad_le` applies once `n` is large, its
deterministic hypotheses being checked at that same `J_n`. Its right side tends to `0` for these
fixed `θ`, `K` and `δ`. The constants in the Chebyshev bounds depend on `k ≤ K`, and the argument
needs no uniformity in `k`: it uses only the lower bounds `X_S ≥ ∑_{k ≤ K} k S_k` and
`S ≥ ∑_{k ≤ K} S_k`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset Filter Topology ProbabilityTheory MathlibExt.Combinatorics.PerfectMatching

private theorem survProd_le_one {X₀ k j : ℕ} (hj : (k : ℝ) + 1 < (X₀ : ℝ) - 2 * j) :
    survProd X₀ k j ≤ 1 := by
  refine prod_le_one₀ (fun i hi => ?_) (fun i hi => ?_)
  · have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast mem_range.mp hi
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  · have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast mem_range.mp hi
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have : 0 ≤ (k : ℝ) / ((X₀ : ℝ) - 2 * i - 1) := div_nonneg hk (by linarith)
    linarith

/-- **The deterministic bounds at the stopping index.** With `η = 1 / (θ² X₀ - 1)` and
`A = θ² X₀ (1 - η)²` (a lower bound for the free half-edges `X₀ - 2 J` at `J = selJ X₀ θ`),
once `A ≥ K² + 2 K + 6`. -/
private theorem bounds_at_selJ {X₀ K : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hX : 5 ≤ θ ^ 2 * X₀)
    (hA : (K : ℝ) ^ 2 + 2 * K + 6 ≤ θ ^ 2 * X₀ * (1 - 1 / (θ ^ 2 * X₀ - 1)) ^ 2) :
    2 * K + 4 + 2 * selJ X₀ θ ≤ X₀ ∧
    (∀ k ≤ K, 0 < (θ * (1 - 1 / (θ ^ 2 * X₀ - 1))) ^ k *
        (1 - (k : ℝ) ^ 2 / (2 * (θ ^ 2 * X₀ * (1 - 1 / (θ ^ 2 * X₀ - 1)) ^ 2 - 1))) ∧
      (θ * (1 - 1 / (θ ^ 2 * X₀ - 1))) ^ k *
        (1 - (k : ℝ) ^ 2 / (2 * (θ ^ 2 * X₀ * (1 - 1 / (θ ^ 2 * X₀ - 1)) ^ 2 - 1))) ≤
        survProd X₀ k (selJ X₀ θ) ∧ survProd X₀ k (selJ X₀ θ) ≤ 1) ∧
    θ * (1 - 1 / (θ ^ 2 * X₀ - 1)) ≤ survProd X₀ 1 (selJ X₀ θ) ∧
    survProd X₀ 1 (selJ X₀ θ) ≤ θ ∧
    (X₀ : ℝ) - 2 * selJ X₀ θ ≤
      θ ^ 2 * X₀ * (1 + 1 / (θ ^ 2 * X₀ * (1 - 1 / (θ ^ 2 * X₀ - 1)) ^ 2 - 2)) ∧
    θ * (1 - 1 / (θ ^ 2 * X₀ - 1)) * X₀ *
        (1 - 1 / (θ ^ 2 * X₀ * (1 - 1 / (θ ^ 2 * X₀ - 1)) ^ 2 - 1)) * (1 - θ) ≤
      survProd X₀ 1 (selJ X₀ θ) * sumInv X₀ (selJ X₀ θ) := by
  obtain ⟨hJ3, hπ, hlow, hAle, hup⟩ := selJ_spec hθ0 hθ1 hX
  set J := selJ X₀ θ
  set η : ℝ := 1 / (θ ^ 2 * X₀ - 1)
  set A : ℝ := θ ^ 2 * X₀ * (1 - η) ^ 2
  set a : ℝ := (X₀ : ℝ) - 2 * J
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hX0 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
  have hη0 : 0 ≤ η := by simp only [η]; apply div_nonneg zero_le_one; linarith
  have hη1 : η ≤ 1 / 4 := by
    simp only [η]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hA6 : 6 ≤ A := by nlinarith
  have haA : A ≤ a := hAle
  have hθη : 0 < θ * (1 - η) := mul_pos hθ0 (by linarith)
  -- (B1)
  have hB1 : 2 * K + 4 + 2 * J ≤ X₀ := by
    have : ((2 * K + 4 + 2 * J : ℕ) : ℝ) ≤ X₀ := by push_cast; simp only [a] at haA; nlinarith
    exact_mod_cast this
  refine ⟨hB1, fun k hk => ?_, hlow, hπ, ?_, ?_⟩
  · have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hk2 : (k : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hk0 hkK 2
    have hfacA : 0 < 1 - (k : ℝ) ^ 2 / (2 * (A - 1)) := by
      rw [sub_pos, div_lt_one (by linarith)]; nlinarith
    have hka : (k : ℝ) + 3 < a := by nlinarith
    have hge := survProd_ge (X₀ := X₀) (k := k) (j := J) hka
    have hfac : 1 - (k : ℝ) ^ 2 / (2 * (A - 1)) ≤ 1 - (k : ℝ) ^ 2 / (2 * (a - 1)) := by
      have : (k : ℝ) ^ 2 / (2 * (a - 1)) ≤ (k : ℝ) ^ 2 / (2 * (A - 1)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      linarith
    refine ⟨mul_pos (pow_pos hθη k) hfacA, ?_, survProd_le_one (by linarith)⟩
    refine le_trans ?_ hge
    exact mul_le_mul (pow_le_pow_left₀ hθη.le hlow k) hfac hfacA.le
      (pow_nonneg (le_trans hθη.le hlow) k)
  · have : 1 / (a - 2) ≤ 1 / (A - 2) := one_div_le_one_div_of_le (by linarith) (by linarith)
    calc a ≤ θ ^ 2 * X₀ * (1 + 1 / (a - 2)) := hup
      _ ≤ θ ^ 2 * X₀ * (1 + 1 / (A - 2)) := by gcongr
  · have hsum := sumInv_ge (X₀ := X₀) (J := J) hJ3
    have hfac : 1 - 1 / (A - 1) ≤ 1 - 1 / (a - 1) := by
      have : 1 / (a - 1) ≤ 1 / (A - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have hfacA : 0 ≤ 1 - 1 / (A - 1) := by
      have : 1 / (A - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hπ1 : 0 ≤ survProd X₀ 1 J := le_trans hθη.le hlow
    calc θ * (1 - η) * X₀ * (1 - 1 / (A - 1)) * (1 - θ)
        ≤ survProd X₀ 1 J * X₀ * (1 - 1 / (a - 1)) * (1 - survProd X₀ 1 J) := by
          have h1 : θ * (1 - η) * X₀ ≤ survProd X₀ 1 J * X₀ :=
            mul_le_mul_of_nonneg_right hlow hX0
          have h2 : θ * (1 - η) * X₀ * (1 - 1 / (A - 1)) ≤
              survProd X₀ 1 J * X₀ * (1 - 1 / (a - 1)) :=
            mul_le_mul h1 hfac hfacA (mul_nonneg hπ1 hX0)
          exact mul_le_mul h2 (by linarith) (by linarith)
            (mul_nonneg (mul_nonneg hπ1 hX0) (le_trans hfacA hfac))
      _ = survProd X₀ 1 J * (X₀ * (1 - 1 / (a - 1)) * (1 - survProd X₀ 1 J)) := by ring
      _ ≤ survProd X₀ 1 J * sumInv X₀ J := mul_le_mul_of_nonneg_left hsum hπ1

/-! ### From the epidemic to the stopped chain -/

theorem epidemicProb_nonneg {n : ℕ} (d : Fin n → ℕ) (simple : Bool) (β ρ : ℝ)
    (hQ : ∀ σ : Matching d, IsRateMatrix (sirRateMatrix (mult σ) β ρ)) (x₀ : Fin n → Fin 3)
    (E : (NNReal → Fin n → Fin 3) → Prop) : 0 ≤ epidemicProb d simple β ρ hQ x₀ E := by
  unfold epidemicProb
  refine div_nonneg (sum_nonneg fun σ _ => ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact MeasureTheory.measureReal_nonneg
  · exact le_rfl

/-- On the multigraph, the epidemic probability of a bad end is at most the annealed one. -/
private theorem epidemicProb_false_le {n : ℕ} {d : Fin n → ℕ} {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hQ : ∀ σ : Matching d, IsRateMatrix (sirRateMatrix (mult σ) β ρ)) (x₀ : Fin n → Fin 3)
    (c : ℝ) :
    epidemicProb d false β ρ hQ x₀ (fun path => c < (count 0 x₀ : ℝ) - finalSusceptible path) ≤
      ((annFinal (d := d) hβ hρ (x₀, univ)).toOuterMeasure
        {y | (count 0 y : ℝ) < count 0 x₀ - c}).toReal := by
  by_cases hne : (MathlibExt.Combinatorics.PerfectMatching.matchingsOn
      (univ : Finset (HalfEdge d))).Nonempty
  · rw [epidemicProb_false_eq_annFinal hβ hρ hQ x₀
      (fun s => c < (count 0 x₀ : ℝ) - s) hne]
    apply le_of_eq
    congr 2
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · have hempty : IsEmpty (Matching d) := ⟨fun σ => hne ⟨σ.1, (mem_matchingsOn_univ σ.1).mpr σ.2⟩⟩
    have : epidemicProb d false β ρ hQ x₀
        (fun path => c < (count 0 x₀ : ℝ) - finalSusceptible path) = 0 := by
      unfold epidemicProb
      simp
    rw [this]
    exact ENNReal.toReal_nonneg

/-- **The fixed-size bound for the multigraph.** Under the deterministic inequalities `hD1` and
`hD2`, the epidemic on the multigraph infects more than `c` vertices with probability at most
the Chebyshev bound of `stopFinal_bad_le`. -/
private theorem epidemicProb_false_le_bound {n : ℕ} {d : Fin n → ℕ} {β ρ : ℝ} (hβ : 0 < β)
    (hρ : 0 ≤ ρ)
    (hQ : ∀ σ : Matching d, IsRateMatrix (sirRateMatrix (mult σ) β ρ)) (x₀ : Fin n → Fin 3)
    (J K : ℕ) (a c : ℝ) (ha : 0 < a) (hJ : 2 * K + 4 + 2 * J ≤ Fintype.card (HalfEdge d))
    (hD1 : (Fintype.card (HalfEdge d) : ℝ) - 2 * J -
        ∑ k ∈ range (K + 1), (k : ℝ) * (survProd (Fintype.card (HalfEdge d)) k J *
          (susc k (d := d) (x₀, univ) - a)) -
        survProd (Fintype.card (HalfEdge d)) 1 J * (r0Count (d := d) x₀ (x₀, univ) - a) -
        survProd (Fintype.card (HalfEdge d)) 1 J *
          (ρ / β * sumInv (Fintype.card (HalfEdge d)) J - a) < 1)
    (hD2 : (count 0 x₀ : ℝ) - c ≤ ∑ k ∈ range (K + 1),
        survProd (Fintype.card (HalfEdge d)) k J * (susc k (d := d) (x₀, univ) - a)) :
    epidemicProb d false β ρ hQ x₀ (fun path => c < (count 0 x₀ : ℝ) - finalSusceptible path) ≤
      ∑ k ∈ range (K + 1), (2 / survProd (Fintype.card (HalfEdge d)) k J) ^ 2 *
          Fintype.card (HalfEdge d) / 2 / a ^ 2 +
        (2 / survProd (Fintype.card (HalfEdge d)) 1 J) ^ 2 * Fintype.card (HalfEdge d) / 2 /
          a ^ 2 +
        (((2 + ρ / β) / survProd (Fintype.card (HalfEdge d)) 1 J) ^ 2 *
            Fintype.card (HalfEdge d) / 2 +
          ∑ v ∈ univ.filter (fun v => x₀ v ≠ 2),
            (d v / survProd (Fintype.card (HalfEdge d)) 1 J) ^ 2) / a ^ 2 := by
  refine (epidemicProb_false_le hβ.le hρ hQ x₀ c).trans (le_trans ?_
    (stopFinal_bad_le hβ hρ x₀ J K a c ha hJ hD1 hD2))
  exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (annFinal_le_stopFinal hβ.le hρ _ _ _)

private theorem div_sq_le_div_sq {c q π : ℝ} (hc : 0 ≤ c) (hq : 0 < q) (hqπ : q ≤ π) :
    (c / π) ^ 2 ≤ (c / q) ^ 2 :=
  pow_le_pow_left₀ (div_nonneg hc (hq.le.trans hqπ)) (div_le_div_of_nonneg_left hc hq hqπ) 2

/-- The Chebyshev bound in terms of the lower bounds `L_k ≤ π_k(J)`, `l₁ ≤ π₁(J)`. -/
private theorem cheb_le {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) {X : ℝ} (hX : 0 ≤ X) (K : ℕ)
    (π L : ℕ → ℝ) (l₁ M β ρ δ : ℝ) (m : ℕ) (hm : 0 < m) (hδ : 0 < δ) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hL : ∀ k ∈ range (K + 1), 0 < L k ∧ L k ≤ π k) (hl₁ : 0 < l₁) (hl₁π : l₁ ≤ π 1)
    (hM : ∑ v ∈ univ.filter (fun v => x₀ v ≠ 2), (d v : ℝ) ^ 2 ≤ M * X) :
    ∑ k ∈ range (K + 1), (2 / π k) ^ 2 * X / 2 / (δ * m) ^ 2 +
        (2 / π 1) ^ 2 * X / 2 / (δ * m) ^ 2 +
        (((2 + ρ / β) / π 1) ^ 2 * X / 2 +
          ∑ v ∈ univ.filter (fun v => x₀ v ≠ 2), (d v / π 1) ^ 2) / (δ * m) ^ 2 ≤
      ∑ k ∈ range (K + 1), (2 / L k) ^ 2 * (X / m) * (1 / m) / (2 * δ ^ 2) +
        (2 / l₁) ^ 2 * (X / m) * (1 / m) / (2 * δ ^ 2) +
        ((2 + ρ / β) / l₁) ^ 2 * (X / m) * (1 / m) / (2 * δ ^ 2) +
        M / m * (X / m) / l₁ ^ 2 / δ ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ1 : 0 < π 1 := hl₁.trans_le hl₁π
  have hρβ : 0 ≤ 2 + ρ / β := by have := div_nonneg hρ hβ.le; linarith
  have e : ∀ c : ℝ, c * X / 2 / (δ * m) ^ 2 = c * (X / m) * (1 / m) / (2 * δ ^ 2) := by
    intro c; field_simp
  have hpos : 0 ≤ X / 2 / (δ * m) ^ 2 := by positivity
  have h1 : ∑ k ∈ range (K + 1), (2 / π k) ^ 2 * X / 2 / (δ * m) ^ 2 ≤
      ∑ k ∈ range (K + 1), (2 / L k) ^ 2 * (X / m) * (1 / m) / (2 * δ ^ 2) := by
    refine sum_le_sum fun k hk => ?_
    rw [← e]
    rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (div_sq_le_div_sq (by norm_num) (hL k hk).1 (hL k hk).2) (by positivity)
  have h2 : (2 / π 1) ^ 2 * X / 2 / (δ * m) ^ 2 ≤
      (2 / l₁) ^ 2 * (X / m) * (1 / m) / (2 * δ ^ 2) := by
    rw [← e, mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_sq_le_div_sq (by norm_num) hl₁ hl₁π) (by positivity)
  have h3 : ((2 + ρ / β) / π 1) ^ 2 * X / 2 / (δ * m) ^ 2 ≤
      ((2 + ρ / β) / l₁) ^ 2 * (X / m) * (1 / m) / (2 * δ ^ 2) := by
    rw [← e, mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_sq_le_div_sq hρβ hl₁ hl₁π) (by positivity)
  have h4 : (∑ v ∈ univ.filter (fun v => x₀ v ≠ 2), (d v / π 1) ^ 2) / (δ * m) ^ 2 ≤
      M / m * (X / m) / l₁ ^ 2 / δ ^ 2 := by
    have hs : ∑ v ∈ univ.filter (fun v => x₀ v ≠ 2), ((d v : ℝ) / π 1) ^ 2 =
        (∑ v ∈ univ.filter (fun v => x₀ v ≠ 2), (d v : ℝ) ^ 2) / π 1 ^ 2 := by
      rw [sum_div]; exact sum_congr rfl fun v _ => div_pow _ _ _
    rw [hs]
    have hMX : 0 ≤ M * X := le_trans (sum_nonneg fun v _ => sq_nonneg _) hM
    calc (∑ v ∈ univ.filter (fun v => x₀ v ≠ 2), (d v : ℝ) ^ 2) / π 1 ^ 2 / (δ * m) ^ 2
        ≤ M * X / π 1 ^ 2 / (δ * m) ^ 2 := by gcongr
      _ ≤ M * X / l₁ ^ 2 / (δ * m) ^ 2 := by
          gcongr
      _ = M / m * (X / m) / l₁ ^ 2 / δ ^ 2 := by field_simp
  have := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
  rw [add_div]
  linarith

/-! ### Asymptotics of the deterministic sequences -/

private theorem tendsto_eta {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n => 1 / (θ ^ 2 * X n - 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => θ ^ 2 * X n - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-1) (hX.const_mul_atTop (by positivity))
  have := h.inv_tendsto_atTop
  simp only [one_div]
  exact this

private theorem tendsto_A {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n => θ ^ 2 * X n * (1 - 1 / (θ ^ 2 * X n - 1)) ^ 2) atTop atTop := by
  have h1 : Tendsto (fun n => (1 - 1 / (θ ^ 2 * X n - 1)) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_eta hX hθ)).pow 2
  exact (hX.const_mul_atTop (by positivity)).atTop_mul_pos one_pos h1

private theorem tendsto_inv_sub {A : ℕ → ℝ} (hA : Tendsto A atTop atTop) (c : ℝ) :
    Tendsto (fun n => 1 / (A n - c)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => A n - c) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-c) hA
  have := h.inv_tendsto_atTop
  simp only [one_div]
  exact this

/-! ### The assembly -/

/-- **Small outbreaks below threshold on the configuration multigraph.** Assume the degree
conditions (D1)–(D6) (`Conditions`), `β > 0`, `ρ ≥ 0` and `α_I = μ_I = 0`. If `R₀ ≤ 1` (`R₀` takes
values in `[0, ∞]`), then for every `ε > 0` the probability, on the configuration multigraph
(`simple = false`), that more than `ε n` of the initially susceptible vertices ever get infected
(`n_S - S_∞ > ε n`) tends to `0`. Neither (G1) nor an initially infective vertex of nonzero degree
is assumed. (`hQ` records that each epidemic rate matrix is a rate matrix.)

Source: [S. Janson, M. Luczak and P. Windridge, *Law of large numbers for the SIR epidemic on a
random graph with given degrees* (Theorem 2.9(i), p. 8, and the remark after it,
p. 9)][janson2014sir], who state Theorem 2.9 under (G1) and remark that it holds without (G1).
The proof here is different: it runs the discrete jump chain of the epidemic, not their
continuous-time martingales. -/
theorem tendsto_epidemicProb_false_of_R0_le_one (d : (n : ℕ) → Fin n → ℕ)
    (x₀ : (n : ℕ) → Fin n → Fin 3) (p : ℕ → ℝ) (αS αR lam μ μS μR β ρ : ℝ)
    (hcond : Conditions d x₀ p αS 0 αR lam μ μS 0 μR ρ) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hQ : ∀ n (σ : Matching (d n)), IsRateMatrix (sirRateMatrix (mult σ) β ρ))
    (hR0 : R0 αS μ β ρ p ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => epidemicProb (d n) false β ρ (hQ n) (x₀ n) fun path =>
      ε * n < (count 0 (x₀ n) : ℝ) - finalSusceptible path) atTop (𝓝 0) := by
  -- the parameters `θ`, `K`, `δ`, chosen before `n`
  obtain ⟨θ, hθ0, hθ1, K, δ, hδ, hC1, hC2⟩ := exists_params hcond.αS_pos hcond.p_nonneg
    hcond.hasSum_p hcond.hasSum_mean.summable (hI αS μ μR β ρ p)
    (fun θ h0 h1 => hI_neg_of_R0_le_one hcond hβ hρ hR0 h0 h1) hε
  -- the deterministic sequences
  set Xn : ℕ → ℕ := fun n => Fintype.card (HalfEdge (d n)) with hXn
  set X : ℕ → ℝ := fun n => (Xn n : ℝ) with hXdef
  set eta : ℕ → ℝ := fun n => 1 / (θ ^ 2 * X n - 1) with heta
  set A : ℕ → ℝ := fun n => θ ^ 2 * X n * (1 - eta n) ^ 2 with hAdef
  set L : ℕ → ℕ → ℝ := fun k n =>
    (θ * (1 - eta n)) ^ k * (1 - (k : ℝ) ^ 2 / 2 * (1 / (A n - 1))) with hLdef
  set s : ℕ → ℕ → ℝ := fun k n => (susc k (d := d n) (x₀ n, univ) : ℝ) with hsdef
  set r : ℕ → ℝ := fun n => (r0Count (d := d n) (x₀ n) (x₀ n, univ) : ℝ) with hrdef
  set c0 : ℕ → ℝ := fun n => (count 0 (x₀ n) : ℝ) with hc0def
  set M : ℕ → ℝ := fun n => (maxDeg (d n) (x₀ n) : ℝ) with hMdef
  have hXinf : Tendsto X atTop atTop := hcond.tendsto_card
  have hXd : Tendsto (fun n : ℕ => X n / n) atTop (𝓝 μ) := hcond.tendsto_card_div
  have hetaT : Tendsto eta atTop (𝓝 0) := tendsto_eta hXinf hθ0
  have hAT : Tendsto A atTop atTop := tendsto_A hXinf hθ0
  have hiA1 := tendsto_inv_sub hAT 1
  have hiA2 := tendsto_inv_sub hAT 2
  have hl1 : Tendsto (fun n => θ * (1 - eta n)) atTop (𝓝 θ) := by
    have := (tendsto_const_nhds (x := θ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hetaT)
    rwa [sub_zero, mul_one] at this
  have hL : ∀ k, Tendsto (L k) atTop (𝓝 (θ ^ k)) := by
    intro k
    have := (hl1.pow k).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (k : ℝ) ^ 2 / 2)).mul hiA1))
    rwa [mul_zero, sub_zero, mul_one] at this
  have hs : ∀ k, Tendsto (fun n : ℕ => s k n / n) atTop (𝓝 (αS * p k)) :=
    hcond.tendsto_susc_div
  have hr : Tendsto (fun n : ℕ => r n / n) atTop (𝓝 μR) := hcond.tendsto_r0_div
  have hc0 : Tendsto (fun n : ℕ => c0 n / n) atTop (𝓝 αS) := hcond.d1S
  have hM : Tendsto (fun n : ℕ => M n / n) atTop (𝓝 0) := hcond.tendsto_maxDeg_div
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  -- the first deterministic inequality, divided by `n`
  set U : ℕ → ℝ := fun n => θ ^ 2 * (X n / n) * (1 + 1 / (A n - 2)) -
      ∑ k ∈ range (K + 1), ((k : ℝ) * (L k n * (s k n / n)) - k * δ) -
      (θ * (1 - eta n) * (r n / n) - δ) -
      (ρ / β * (θ * (1 - eta n)) * (X n / n) * (1 - 1 / (A n - 1)) * (1 - θ) - δ) with hUdef
  have hUT : Tendsto U atTop (𝓝 (θ ^ 2 * μ * (1 + 0) -
      ∑ k ∈ range (K + 1), ((k : ℝ) * (θ ^ k * (αS * p k)) - k * δ) -
      (θ * μR - δ) - (ρ / β * θ * μ * (1 - 0) * (1 - θ) - δ))) :=
    ((((tendsto_const_nhds.mul hXd).mul (tendsto_const_nhds.add hiA2)).sub
      (tendsto_finsetSum _ fun k _ => ((tendsto_const_nhds.mul ((hL k).mul (hs k))).sub
        tendsto_const_nhds))).sub ((hl1.mul hr).sub tendsto_const_nhds)).sub
      (((((tendsto_const_nhds.mul hl1).mul hXd).mul (tendsto_const_nhds.sub hiA1)).mul
        tendsto_const_nhds).sub tendsto_const_nhds)
  have hLim1 : θ ^ 2 * μ * (1 + 0) -
      ∑ k ∈ range (K + 1), ((k : ℝ) * (θ ^ k * (αS * p k)) - k * δ) -
      (θ * μR - δ) - (ρ / β * θ * μ * (1 - 0) * (1 - θ) - δ) < 0 := by
    have e1 : ∑ k ∈ range (K + 1), ((k : ℝ) * (θ ^ k * (αS * p k)) - k * δ) =
        αS * ∑ k ∈ range (K + 1), (k : ℝ) * p k * θ ^ k -
          δ * ∑ k ∈ range (K + 1), (k : ℝ) := by
      rw [sum_sub_distrib, mul_sum, mul_sum]
      congr 1 <;> exact sum_congr rfl fun k _ => by ring
    have e2 : θ ^ 2 * μ * (1 + 0) -
        ∑ k ∈ range (K + 1), ((k : ℝ) * (θ ^ k * (αS * p k)) - k * δ) -
        (θ * μR - δ) - (ρ / β * θ * μ * (1 - 0) * (1 - θ) - δ) =
        hI αS μ μR β ρ p θ + αS * (∑' k : ℕ, (k : ℝ) * p k * θ ^ k -
          ∑ k ∈ range (K + 1), (k : ℝ) * p k * θ ^ k) +
          δ * (∑ k ∈ range (K + 1), (k : ℝ) + 2) := by
      rw [e1]; unfold hI hS; ring
    rw [e2]; exact hC2
  -- the second deterministic inequality, divided by `n`
  set V : ℕ → ℝ := fun n =>
    ∑ k ∈ range (K + 1), (L k n * (s k n / n) - δ) - c0 n / n + ε with hVdef
  have hVT : Tendsto V atTop
      (𝓝 (∑ k ∈ range (K + 1), (θ ^ k * (αS * p k) - δ) - αS + ε)) :=
    ((tendsto_finsetSum _ fun k _ => ((hL k).mul (hs k)).sub tendsto_const_nhds).sub hc0).add
      tendsto_const_nhds
  have hLim2 : 0 < ∑ k ∈ range (K + 1), (θ ^ k * (αS * p k) - δ) - αS + ε := by
    have e2 : ∑ k ∈ range (K + 1), (θ ^ k * (αS * p k) - δ) =
        αS * ∑ k ∈ range (K + 1), p k * θ ^ k - (K + 1) * δ := by
      rw [sum_sub_distrib, mul_sum, sum_const, card_range, nsmul_eq_mul]
      push_cast
      congr 1
      exact sum_congr rfl fun k _ => by ring
    rw [e2]; linarith
  -- the Chebyshev bound
  set u : ℕ → ℝ := fun n =>
    ∑ k ∈ range (K + 1), (2 / L k n) ^ 2 * (X n / n) * (1 / n) / (2 * δ ^ 2) +
      (2 / (θ * (1 - eta n))) ^ 2 * (X n / n) * (1 / n) / (2 * δ ^ 2) +
      ((2 + ρ / β) / (θ * (1 - eta n))) ^ 2 * (X n / n) * (1 / n) / (2 * δ ^ 2) +
      M n / n * (X n / n) / (θ * (1 - eta n)) ^ 2 / δ ^ 2 with hudef
  have huT : Tendsto u atTop (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ => ∑ k ∈ range (K + 1),
        (2 / L k n) ^ 2 * (X n / n) * (1 / n) / (2 * δ ^ 2)) atTop
        (𝓝 (∑ k ∈ range (K + 1), (2 / θ ^ k) ^ 2 * μ * 0 / (2 * δ ^ 2))) :=
      tendsto_finsetSum (range (K + 1)) (fun k _ =>
        (((((tendsto_const_nhds (x := (2 : ℝ))).div (hL k) (pow_ne_zero k hθ0.ne')).pow 2).mul
          hXd).mul hinv).div_const (2 * δ ^ 2))
    have t2 : Tendsto (fun n : ℕ => (2 / (θ * (1 - eta n))) ^ 2 * (X n / n) * (1 / n) /
        (2 * δ ^ 2)) atTop (𝓝 ((2 / θ) ^ 2 * μ * 0 / (2 * δ ^ 2))) :=
      (((((tendsto_const_nhds (x := (2 : ℝ))).div hl1 hθ0.ne').pow 2).mul hXd).mul
        hinv).div_const (2 * δ ^ 2)
    have t3 : Tendsto (fun n : ℕ => ((2 + ρ / β) / (θ * (1 - eta n))) ^ 2 * (X n / n) *
        (1 / n) / (2 * δ ^ 2)) atTop (𝓝 (((2 + ρ / β) / θ) ^ 2 * μ * 0 / (2 * δ ^ 2))) :=
      (((((tendsto_const_nhds (x := 2 + ρ / β)).div hl1 hθ0.ne').pow 2).mul hXd).mul
        hinv).div_const (2 * δ ^ 2)
    have t4 : Tendsto (fun n : ℕ => M n / n * (X n / n) / (θ * (1 - eta n)) ^ 2 / δ ^ 2) atTop
        (𝓝 (0 * μ / θ ^ 2 / δ ^ 2)) :=
      ((hM.mul hXd).div (hl1.pow 2) (pow_ne_zero 2 hθ0.ne')).div_const (δ ^ 2)
    have h := ((t1.add t2).add t3).add t4
    simp only [mul_zero, zero_div, sum_const_zero, add_zero, zero_mul] at h
    exact h
  -- the eventual inequalities
  have ev1 : ∀ᶠ n : ℕ in atTop, 5 ≤ θ ^ 2 * X n :=
    (hXinf.const_mul_atTop (by positivity)).eventually_ge_atTop 5
  have ev2 : ∀ᶠ n : ℕ in atTop, (K : ℝ) ^ 2 + 2 * K + 6 ≤ A n := hAT.eventually_ge_atTop _
  have ev3 : ∀ᶠ n : ℕ in atTop, U n < 0 := hUT.eventually (gt_mem_nhds hLim1)
  have ev4 : ∀ᶠ n : ℕ in atTop, 0 < V n := hVT.eventually (lt_mem_nhds hLim2)
  have ev5 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  refine squeeze_zero' (Eventually.of_forall fun n => epidemicProb_nonneg _ _ _ _ _ _ _) ?_ huT
  filter_upwards [ev1, ev2, ev3, ev4, ev5] with n h1 h2 h3 h4 h5
  obtain ⟨hB1, hB2, hB3, hB3', hB4, hB5⟩ := bounds_at_selJ (X₀ := Xn n) (K := K) hθ0 hθ1 h1 h2
  set J := selJ (Xn n) θ with hJ
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  have hδn : 0 ≤ δ * n := by positivity
  have hη : eta n ≤ 1 / 4 := by
    change 1 / (θ ^ 2 * X n - 1) ≤ 1 / 4
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hl1pos : 0 < θ * (1 - eta n) := mul_pos hθ0 (by linarith)
  have hLk : ∀ k ∈ range (K + 1), 0 < L k n ∧ L k n ≤ survProd (Xn n) k J ∧
      survProd (Xn n) k J ≤ 1 := by
    intro k hk
    have hb := hB2 k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have hLk' : L k n = (θ * (1 - eta n)) ^ k * (1 - (k : ℝ) ^ 2 / (2 * (A n - 1))) := by
      change (θ * (1 - eta n)) ^ k * (1 - (k : ℝ) ^ 2 / 2 * (1 / (A n - 1))) = _
      rw [div_mul_div_comm, mul_one]
    rw [hLk']
    exact hb
  have hπ1le : survProd (Xn n) 1 J ≤ 1 := hB3'.trans hθ1.le
  -- the first deterministic inequality
  have hD1 : (Xn n : ℝ) - 2 * J -
      ∑ k ∈ range (K + 1), (k : ℝ) * (survProd (Xn n) k J * (s k n - δ * n)) -
      survProd (Xn n) 1 J * (r n - δ * n) -
      survProd (Xn n) 1 J * (ρ / β * sumInv (Xn n) J - δ * n) < 1 := by
    have hT2 : ∀ k ∈ range (K + 1), (k : ℝ) * (L k n * s k n) - k * (δ * n) ≤
        (k : ℝ) * (survProd (Xn n) k J * (s k n - δ * n)) := by
      intro k hk
      obtain ⟨-, hLπ, hπ1⟩ := hLk k hk
      have hs0 : 0 ≤ s k n := Nat.cast_nonneg _
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have h' : L k n * s k n - δ * n ≤ survProd (Xn n) k J * (s k n - δ * n) := by
        have ha := mul_le_mul_of_nonneg_right hLπ hs0
        have hb := mul_le_mul_of_nonneg_right hπ1 hδn
        rw [one_mul] at hb
        rw [mul_sub]; linarith
      have := mul_le_mul_of_nonneg_left h' hk0
      linarith
    have hsum := sum_le_sum hT2
    have hT3 : θ * (1 - eta n) * r n - δ * n ≤ survProd (Xn n) 1 J * (r n - δ * n) := by
      have hr0 : 0 ≤ r n := Nat.cast_nonneg _
      have ha := mul_le_mul_of_nonneg_right hB3 hr0
      have hb := mul_le_mul_of_nonneg_right hπ1le hδn
      rw [one_mul] at hb
      rw [mul_sub]; linarith
    have hT4 : ρ / β * (θ * (1 - eta n) * X n * (1 - 1 / (A n - 1)) * (1 - θ)) - δ * n ≤
        survProd (Xn n) 1 J * (ρ / β * sumInv (Xn n) J - δ * n) := by
      have hρβ : 0 ≤ ρ / β := div_nonneg hρ hβ.le
      have h := mul_le_mul_of_nonneg_left hB5 hρβ
      have hb := mul_le_mul_of_nonneg_right hπ1le hδn
      rw [one_mul] at hb
      have e : survProd (Xn n) 1 J * (ρ / β * sumInv (Xn n) J - δ * n) =
          ρ / β * (survProd (Xn n) 1 J * sumInv (Xn n) J) - survProd (Xn n) 1 J * (δ * n) := by
        ring
      rw [e]; linarith
    have e1 : (n : ℝ) * (θ ^ 2 * (X n / n) * (1 + 1 / (A n - 2))) =
        θ ^ 2 * X n * (1 + 1 / (A n - 2)) := by field_simp
    have e2 : (n : ℝ) * ∑ k ∈ range (K + 1), ((k : ℝ) * (L k n * (s k n / n)) - k * δ) =
        ∑ k ∈ range (K + 1), ((k : ℝ) * (L k n * s k n) - k * (δ * n)) := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by field_simp
    have e3 : (n : ℝ) * (θ * (1 - eta n) * (r n / n) - δ) = θ * (1 - eta n) * r n - δ * n := by
      field_simp
    have e4 : (n : ℝ) * (ρ / β * (θ * (1 - eta n)) * (X n / n) * (1 - 1 / (A n - 1)) * (1 - θ) -
        δ) = ρ / β * (θ * (1 - eta n) * X n * (1 - 1 / (A n - 1)) * (1 - θ)) - δ * n := by
      field_simp
    have hUn : (n : ℝ) * U n = θ ^ 2 * X n * (1 + 1 / (A n - 2)) -
        ∑ k ∈ range (K + 1), ((k : ℝ) * (L k n * s k n) - k * (δ * n)) -
        (θ * (1 - eta n) * r n - δ * n) -
        (ρ / β * (θ * (1 - eta n) * X n * (1 - 1 / (A n - 1)) * (1 - θ)) - δ * n) := by
      change (n : ℝ) * (θ ^ 2 * (X n / n) * (1 + 1 / (A n - 2)) -
        ∑ k ∈ range (K + 1), ((k : ℝ) * (L k n * (s k n / n)) - k * δ) -
        (θ * (1 - eta n) * (r n / n) - δ) -
        (ρ / β * (θ * (1 - eta n)) * (X n / n) * (1 - 1 / (A n - 1)) * (1 - θ) - δ)) = _
      rw [mul_sub, mul_sub, mul_sub, e1, e2, e3, e4]
    have hneg : (n : ℝ) * U n < 0 := mul_neg_of_pos_of_neg hn h3
    have hB4' : (Xn n : ℝ) - 2 * J ≤ θ ^ 2 * X n * (1 + 1 / (A n - 2)) := hB4
    linarith
  -- the second deterministic inequality
  have hD2 : c0 n - ε * n ≤ ∑ k ∈ range (K + 1), survProd (Xn n) k J * (s k n - δ * n) := by
    have hT : ∀ k ∈ range (K + 1), L k n * s k n - δ * n ≤
        survProd (Xn n) k J * (s k n - δ * n) := by
      intro k hk
      obtain ⟨-, hLπ, hπ1⟩ := hLk k hk
      have hs0 : 0 ≤ s k n := Nat.cast_nonneg _
      have ha := mul_le_mul_of_nonneg_right hLπ hs0
      have hb := mul_le_mul_of_nonneg_right hπ1 hδn
      rw [one_mul] at hb
      rw [mul_sub]; linarith
    have hsum := sum_le_sum hT
    have hVn : (n : ℝ) * V n = ∑ k ∈ range (K + 1), (L k n * s k n - δ * n) - c0 n + ε * n := by
      change (n : ℝ) * (∑ k ∈ range (K + 1), (L k n * (s k n / n) - δ) - c0 n / n + ε) = _
      rw [mul_add, mul_sub, mul_sum]
      have e : ∀ k ∈ range (K + 1), (n : ℝ) * (L k n * (s k n / n) - δ) = L k n * s k n - δ * n :=
        fun k _ => by field_simp
      rw [sum_congr rfl e]
      field_simp
    have hpos : (0 : ℝ) < n * V n := mul_pos hn h4
    linarith
  have hP := epidemicProb_false_le_bound hβ hρ (hQ n) (x₀ n) J K (δ * n) (ε * n)
    (by positivity) hB1 hD1 hD2
  have hC := cheb_le (d n) (x₀ n) (X := X n) (Nat.cast_nonneg _) K
    (fun k => survProd (Xn n) k J) (fun k => L k n) (θ * (1 - eta n)) (M n) β ρ δ n h5 hδ hβ hρ
    (fun k hk => ⟨(hLk k hk).1, (hLk k hk).2.1⟩) hl1pos hB3 (sum_sq_le_maxDeg (d n) (x₀ n))
  exact hP.trans hC

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
