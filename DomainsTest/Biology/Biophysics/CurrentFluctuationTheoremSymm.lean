/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.CurrentFluctuationTheoremSymm
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.UniformSpace.Matrix

/-!
# Tests for `Domains.Biology.Biophysics.CurrentFluctuationTheoremSymm`

1. Positive nonzero test (`test_Q_symm_triangle_network`):
   3-state reversible triangle network on `Fin 3` with spanning tree `0 — 1 — 2`, single chord
   `2 → 0`, forward cycle rates $2$, and reverse cycle rates $1$ (nonzero cycle affinity
   $\mathcal{A} = 3 \ln 2 \ne 0$), verifying all `SchnakenbergNetwork.Valid` hypotheses and
   applying `Q_symm` at $\lambda = \ln 2$ to obtain state-independent existence and
   $Q(\ln 2) = Q(2 \ln 2)$.
2. Genuine negative boundary test (`test_boundary_irreversible_cycle_breaks_Q_symm`):
   drops only `pos_iff` (reversibility) by setting reverse rates to $0$ on the 3-state directed
   cycle $0 \to 1 \to 2 \to 0$ (all forward rates $1$, chord $2 \to 0$). Then $\mathcal{A} = 0$,
   $Q(0, \lambda) = 1 - e^{-\lambda / 3}$, and $Q(0, 3) = 1 - e^{-1} \ne 1 - e = Q(0, -3)$.
-/

open Filter Topology WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
open scoped Matrix

namespace DomainsTest.Biology.Biophysics.CurrentFluctuationTheoremSymm

open scoped Matrix.Norms.Operator in
private lemma exp_entry_tsum_fin3 (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    NormedSpace.exp X i j = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (X ^ k) i j := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  let ev : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i)
  have hev := ev.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) X)
  have hev_apply : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, ev M = M i j := fun _ => rfl
  simpa [hev_apply, smul_eq_mul] using hev

open scoped Matrix.Norms.Operator in
private lemma exp_entry_summable_fin3 (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (X ^ k) i j) := by
  let ev : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i)
  have h1 := ev.summable (NormedSpace.expSeries_summable' (𝕂 := ℝ) X)
  have hev_apply : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, ev M = M i j := fun _ => rfl
  simpa [hev_apply, smul_eq_mul] using h1

private lemma exp_smul_one_fin3 (a : ℝ) :
    NormedSpace.exp (a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      Real.exp a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  rw [exp_entry_tsum_fin3]
  simp only [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    congr 1; ext k; ring
  · simp [hij]

/-- The 3-vertex path graph `0 — 1 — 2` on `Fin 3`. -/
private def path3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel path3.Adj := fun u v => by
  unfold path3; infer_instance

private lemma path3_isTree : path3.IsTree := by
  constructor
  · constructor
    intro u v
    have h01 : path3.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
    have h12 : path3.Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01
    · exact h01.trans h12
    · exact h01.symm
    · exact SimpleGraph.Reachable.refl _
    · exact h12
    · exact (h01.trans h12).symm
    · exact h12.symm
    · exact SimpleGraph.Reachable.refl _
  · intro v p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnd : p.support.tail.Nodup := hp.support_nodup
    have hcard : p.support.tail.length ≤ Fintype.card (Fin 3) := by
      simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ p.support.tail.toFinset
    have hlen_eq : p.support.tail.length = p.length := by
      simp [SimpleGraph.Walk.length_support]
    have hlen3 : p.length = 3 := by
      simp only [Fintype.card_fin] at hcard
      omega
    cases p with
    | nil => simp at hlen3
    | @cons _ b _ hab p1 =>
      cases p1 with
      | nil => simp at hlen3
      | @cons _ c _ hbc p2 =>
        cases p2 with
        | nil => simp at hlen3
        | @cons _ d _ hcd p3 =>
          cases p3 with
          | nil =>
            have htri : ∀ x y z : Fin 3,
                path3.Adj x y → path3.Adj y z → path3.Adj z x → False := by decide
            exact htri v b c hab hbc hcd
          | cons _ _ => simp at hlen3

/-- 3-state reversible triangle network with forward rates `2` and reverse rates `1`. -/
private def triNet : SchnakenbergNetwork (Fin 3) Unit where
  W u v :=
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 2
    else if (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 2) then 1
    else 0
  T := path3
  chord _ := (2, 0)

private lemma triNet_valid : triNet.Valid where
  nonneg := fun u v => by fin_cases u <;> fin_cases v <;> simp [triNet]
  pos_iff := fun u v _ => by fin_cases u <;> fin_cases v <;> simp [triNet]
  isTree := path3_isTree
  tree_pos := fun u v h => by fin_cases u <;> fin_cases v <;> simp_all [triNet, path3]
  chord_pos := fun _ => by simp [triNet, path3]
  chord_unique := fun u v hne hpos hnotT => by
    fin_cases u <;> fin_cases v <;> simp_all [triNet, path3]
    · exact ⟨((), false), rfl, fun ⟨⟨⟩, b⟩ hb => by cases b <;> simp_all⟩
    · exact ⟨((), true), rfl, fun ⟨⟨⟩, b⟩ hb => by cases b <;> simp_all⟩

/-- Positive nonzero test: `Q_symm` on the reversible 3-state triangle network with nonzero cycle
affinity $\mathcal{A} = 3 \ln 2 \ne 0$. -/
theorem test_Q_symm_triangle_network :
    (∃ q : ℝ, ∀ ω₀ : Fin 3,
      Tendsto (fun t : ℝ => -(1 / t) * Real.log (triNet.genFun (fun _ => Real.log 2) t ω₀))
        atTop (𝓝 q)) ∧
    triNet.affinity triNet_valid.isTree () = 3 * Real.log 2 ∧
    triNet.affinity triNet_valid.isTree () ≠ 0 ∧
    triNet.Q 0 (fun _ => Real.log 2) = triNet.Q 0 (fun _ => 2 * Real.log 2) := by
  have hres := Q_symm triNet triNet_valid (fun _ => Real.log 2)
  have hpath02 : triNet.treePath triNet_valid.isTree 0 2 =
      SimpleGraph.Walk.cons (show path3.Adj 0 1 by decide)
        (SimpleGraph.Walk.cons (show path3.Adj 1 2 by decide) SimpleGraph.Walk.nil) := by
    have hp : (SimpleGraph.Walk.cons (show path3.Adj 0 1 by decide)
        (SimpleGraph.Walk.cons (show path3.Adj 1 2 by decide) SimpleGraph.Walk.nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      decide
    exact ((triNet_valid.isTree.existsUnique_path 0 2).choose_spec.2 _ hp).symm
  have haff : triNet.affinity triNet_valid.isTree () = 3 * Real.log 2 := by
    rw [SchnakenbergNetwork.affinity]
    change Real.log (triNet.W 2 0 / triNet.W 0 2) +
      ((triNet.treePath triNet_valid.isTree 0 2).darts.map fun d =>
        Real.log (triNet.W d.fst d.snd / triNet.W d.snd d.fst)).sum = 3 * Real.log 2
    rw [hpath02]
    simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, triNet]
    norm_num
    ring
  have haff_ne : triNet.affinity triNet_valid.isTree () ≠ 0 := by
    rw [haff]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hsym := hres.2 0
  have hlam : (fun l : Unit => triNet.affinity triNet_valid.isTree l - Real.log 2) =
      fun _ => 2 * Real.log 2 := by
    funext ⟨⟩
    rw [haff]
    ring
  rw [hlam] at hsym
  exact ⟨hres.1, haff, haff_ne, hsym⟩

/-- Irreversible 3-state directed cycle `0 → 1 → 2 → 0` (drops only `pos_iff`). -/
private def irrevNet : SchnakenbergNetwork (Fin 3) Unit where
  W u v := if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1 else 0
  T := path3
  chord _ := (2, 0)

/-- Negative boundary test: dropping only reversibility (`pos_iff`) on the 3-state directed cycle
breaks `Q(λ) = Q(𝒜 - λ)`: here $\mathcal{A} = 0$, $Q(0, 3) = 1 - e^{-1}$, and
$Q(0, -3) = 1 - e \ne 1 - e^{-1}$. -/
theorem test_boundary_irreversible_cycle_breaks_Q_symm :
    irrevNet.Q 0 (fun _ => (3 : ℝ)) ≠
      irrevNet.Q 0 (fun l => irrevNet.affinity path3_isTree l - 3) := by
  have haff : irrevNet.affinity path3_isTree () = 0 := by
    have hpath02 : irrevNet.treePath path3_isTree 0 2 =
        SimpleGraph.Walk.cons (show path3.Adj 0 1 by decide)
          (SimpleGraph.Walk.cons (show path3.Adj 1 2 by decide) SimpleGraph.Walk.nil) := by
      have hp : (SimpleGraph.Walk.cons (show path3.Adj 0 1 by decide)
          (SimpleGraph.Walk.cons (show path3.Adj 1 2 by decide) SimpleGraph.Walk.nil)).IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        decide
      exact ((path3_isTree.existsUnique_path 0 2).choose_spec.2 _ hp).symm
    change Real.log (irrevNet.W 2 0 / irrevNet.W 0 2) +
      ((irrevNet.treePath path3_isTree 0 2).darts.map fun d =>
        Real.log (irrevNet.W d.fst d.snd / irrevNet.W d.snd d.fst)).sum = 0
    rw [hpath02]
    simp [irrevNet]
  -- For any `a : ℝ`, left eigenvector `w = ![1, e^{-a/3}, e^{-2a/3}]` of `irrevNet.tilted`
  -- has eigenvalue `e^{-a/3} - 1`, forcing `irrevNet.Q 0 (fun _ => a) = 1 - e^{-a/3}`.
  have hQ_val : ∀ a : ℝ, irrevNet.Q 0 (fun _ => a) = 1 - Real.exp (-a / 3) := by
    intro a
    let L := irrevNet.tilted (fun _ => a)
    let w : Fin 3 → ℝ := ![1, Real.exp (-a / 3), Real.exp (-2 * a / 3)]
    let μ : ℝ := Real.exp (-a / 3) - 1
    have hw_eig : w ᵥ* L = μ • w := by
      ext j
      fin_cases j
      · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, w, L, μ,
          SchnakenbergNetwork.tilted, SchnakenbergNetwork.increment, irrevNet,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        norm_num
        ring
      · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, w, L, μ,
          SchnakenbergNetwork.tilted, SchnakenbergNetwork.increment, irrevNet,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        norm_num
        have h1 : Real.exp (-(2 * a) / 3) = Real.exp (-a / 3) * Real.exp (-a / 3) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1]; ring
      · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, w, L, μ,
          SchnakenbergNetwork.tilted, SchnakenbergNetwork.increment, irrevNet,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        norm_num
        have h1 : Real.exp (-a) = Real.exp (-a / 3) * Real.exp (-(2 * a) / 3) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1]; ring
    have hw_pow : ∀ k : ℕ, w ᵥ* (L ^ k) = (μ ^ k) • w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hw_eig, smul_smul,
          pow_succ]
    have hw_exp : ∀ t : ℝ, ∑ i : Fin 3, w i * NormedSpace.exp (t • L) i 0 = Real.exp (t * μ) := by
      intro t
      have htsum : ∀ i : Fin 3,
          NormedSpace.exp (t • L) i 0 = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ((t • L) ^ k) i 0 :=
        fun i => exp_entry_tsum_fin3 (t • L) i 0
      have hsumm : ∀ i : Fin 3,
          Summable (fun k : ℕ => w i * ((k.factorial : ℝ)⁻¹ * ((t • L) ^ k) i 0)) :=
        fun i => (exp_entry_summable_fin3 (t • L) i 0).mul_left (w i)
      simp_rw [htsum, ← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun i _ => hsumm i)]
      have hterm : ∀ k : ℕ,
          ∑ i : Fin 3, w i * ((k.factorial : ℝ)⁻¹ * ((t • L) ^ k) i 0) =
            (k.factorial : ℝ)⁻¹ * (t * μ) ^ k := by
        intro k
        have h1 : ∑ i : Fin 3, w i * ((k.factorial : ℝ)⁻¹ * ((t • L) ^ k) i 0) =
            (k.factorial : ℝ)⁻¹ * t ^ k * (w ᵥ* (L ^ k)) 0 := by
          simp only [Matrix.vecMul, dotProduct, smul_pow, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hw_pow k]
        simp only [Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero, mul_one, mul_pow]
        ring
      simp_rw [hterm]
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      congr 1; ext k; ring
    have hnonneg : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 3, 0 ≤ NormedSpace.exp (t • L) i 0 := by
      intro t ht i
      let B : Matrix (Fin 3) (Fin 3) ℝ := L + (1 : ℝ) • 1
      have hB : ∀ x y : Fin 3, 0 ≤ B x y := by
        intro x y
        fin_cases x <;> fin_cases y <;>
          simp [B, L, SchnakenbergNetwork.tilted, SchnakenbergNetwork.increment, irrevNet,
            Real.exp_nonneg]
      have hsplit : t • L = (-t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • B := by
        ext x y; simp [B]
      have hcomm : Commute ((-t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (t • B) := by
        simp [Commute, SemiconjBy]
      rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_fin3,
        smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
      refine mul_nonneg (Real.exp_nonneg _) ?_
      rw [exp_entry_tsum_fin3]
      refine tsum_nonneg fun k => ?_
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
      have hpow : ∀ m : ℕ, ∀ x y : Fin 3, 0 ≤ (B ^ m) x y := by
        intro m; induction m with
        | zero => intro x y; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
        | succ m ih =>
          intro x y; rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hB z y)
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht k) (hpow k i 0))
    let wmin : ℝ := (Finset.univ : Finset (Fin 3)).inf' Finset.univ_nonempty w
    let wmax : ℝ := (Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty w
    have hw_pos : ∀ i : Fin 3, 0 < w i := fun i => by
      fin_cases i <;> simp [w, Real.exp_pos]
    have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff _).mpr fun i _ => hw_pos i
    have hwmax_pos : 0 < wmax := lt_of_lt_of_le hwmin_pos
      (le_trans (Finset.inf'_le w (Finset.mem_univ 0)) (Finset.le_sup' w (Finset.mem_univ 0)))
    have hlim : Tendsto (fun t : ℝ => -(1 / t) * Real.log (irrevNet.genFun (fun _ => a) t 0))
        atTop (𝓝 (-μ)) := by
      have hlow : Tendsto (fun t : ℝ => -(1 / t) * (t * μ - Real.log wmin)) atTop (𝓝 (-μ)) := by
        have h1 : Tendsto (fun t : ℝ => -μ + Real.log wmin / t) atTop (𝓝 (-μ + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']
        ring
      have hhigh : Tendsto (fun t : ℝ => -(1 / t) * (t * μ - Real.log wmax)) atTop (𝓝 (-μ)) := by
        have h1 : Tendsto (fun t : ℝ => -μ + Real.log wmax / t) atTop (𝓝 (-μ + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']
        ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hle : wmin * irrevNet.genFun (fun _ => a) t 0 ≤ Real.exp (t * μ) := by
          rw [← hw_exp t, SchnakenbergNetwork.genFun, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (Finset.inf'_le w (Finset.mem_univ i)) (hnonneg t ht.le i)
        have hgp : 0 < irrevNet.genFun (fun _ => a) t 0 := by
          have hge : Real.exp (t * μ) ≤ wmax * irrevNet.genFun (fun _ => a) t 0 := by
            rw [← hw_exp t, SchnakenbergNetwork.genFun, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
              (Finset.le_sup' w (Finset.mem_univ i)) (hnonneg t ht.le i)
          nlinarith [Real.exp_pos (t * μ)]
        have hlog := Real.log_le_log (mul_pos hwmin_pos hgp) hle
        rw [Real.log_mul hwmin_pos.ne' hgp.ne', Real.log_exp] at hlog
        have hneg : -(1 / t) ≤ 0 := by
          have : 0 < 1 / t := by positivity
          linarith
        exact mul_le_mul_of_nonpos_left (by linarith) hneg
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hge : Real.exp (t * μ) ≤ wmax * irrevNet.genFun (fun _ => a) t 0 := by
          rw [← hw_exp t, SchnakenbergNetwork.genFun, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (Finset.le_sup' w (Finset.mem_univ i)) (hnonneg t ht.le i)
        have hgp : 0 < irrevNet.genFun (fun _ => a) t 0 := by
          nlinarith [Real.exp_pos (t * μ)]
        have hlog := Real.log_le_log (Real.exp_pos (t * μ)) hge
        rw [Real.log_mul hwmax_pos.ne' hgp.ne', Real.log_exp] at hlog
        have hneg : -(1 / t) ≤ 0 := by
          have : 0 < 1 / t := by positivity
          linarith
        exact mul_le_mul_of_nonpos_left (by linarith) hneg
    rw [SchnakenbergNetwork.Q, hlim.limUnder_eq]
    dsimp only [μ]
    ring
  have hlam' : (fun l : Unit => irrevNet.affinity path3_isTree l - 3) = fun _ => (-3 : ℝ) := by
    funext ⟨⟩; rw [haff]; ring
  rw [hlam', hQ_val 3, hQ_val (-3)]
  have hlt : Real.exp (-3 / 3 : ℝ) < Real.exp (-(-3) / 3 : ℝ) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

end DomainsTest.Biology.Biophysics.CurrentFluctuationTheoremSymm
