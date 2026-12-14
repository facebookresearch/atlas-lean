/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.EReal.Operations
public import MathlibExt.Probability.LegendreTransform
public import Domains.Biology.Biophysics.CurrentFluctuationTheorem

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Matrix

/-!
# The fluctuation theorem for currents along Schnakenberg cycles

This module proves Andrieux and Gaspard's (2007) fluctuation theorem for chord currents in a finite
reversible Markov jump process with spanning tree $T$ and oriented chords $l \in \iota$:

1. For every real tilt vector $\lambda \in \mathbb{R}^\iota$, the scaled cumulant generating
   function
   $$Q(\lambda) = \lim_{t \to \infty} -\frac{1}{t}
     \ln \sum_{\omega'} (\exp(t L_\lambda))_{\omega', \omega_0}$$
   exists and is independent of the initial state $\omega_0 \in \Omega$.
2. $Q$ satisfies the Gallavotti–Cohen / Andrieux–Gaspard symmetry
   $$Q(\lambda) = Q(\mathcal{A} - \lambda),$$
   where $\mathcal{A}_l = \ln \frac{W(a_l \to b_l)}{W(b_l \to a_l)} + \sum_{e \in P(b_l \to a_l)}
   \ln \frac{W(e)}{W(-e)}$ is the Schnakenberg affinity of the fundamental cycle of chord $l$.

The proof avoids Perron–Frobenius spectral theory entirely: positivity of $\exp(t L_\lambda)$ for
$t > 0$ follows from Metzler shifting and spanning-tree connectedness, existence and
state-independence follow from continuous-time Fekete subadditivity on the total matrix sum
$S(t) = \sum_{\omega', \omega_0} (\exp(t L_\lambda))_{\omega', \omega_0}$, and the symmetry
follows from the diagonal similarity $D^{-1} L_\lambda D = (L_{\mathcal{A} - \lambda})^\top$
built from the spanning-tree potential $U(\omega)$.

## References

* D. Andrieux and P. Gaspard, *Fluctuation theorem for currents and Schnakenberg network theory*,
  Journal of Statistical Physics 127 (2007), 107–131, arXiv:cond-mat/0512254, Eq. (39).
* J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Reviews of Modern Physics 48 (1976), 571–585.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

open Filter Topology MathlibExt.Probability.LegendreTransform
open scoped InnerProductSpace Matrix

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]

/-- Given `hT : M.T.IsTree`, the unique simple path (walk) in the spanning tree `M.T` from `v` to
`w`. -/
noncomputable def SchnakenbergNetwork.treePath (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree)
    (v w : Ω) : M.T.Walk v w :=
  (hT.existsUnique_path v w).choose

/-- The **affinity** of the fundamental cycle of chord `l = (a, b)`:
`ln (W(a → b) / W(b → a)) + ∑ ln (W(u → v) / W(v → u))` over the steps `u → v` of the tree path
from `b` back to `a`. -/
noncomputable def SchnakenbergNetwork.affinity (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree)
    (l : ι) : ℝ :=
  Real.log (M.W (M.chord l).1 (M.chord l).2 / M.W (M.chord l).2 (M.chord l).1) +
    ((M.treePath hT (M.chord l).2 (M.chord l).1).darts.map fun d =>
      Real.log (M.W d.fst d.snd / M.W d.snd d.fst)).sum

/-- The **current generating function** `E_{ω₀}[exp(-∑_l λ_l G_l(t))] = ∑_{ω'} (exp(t L_λ))(ω', ω₀)`
from the initial state `ω₀`. -/
noncomputable def SchnakenbergNetwork.genFun (M : SchnakenbergNetwork Ω ι) (lam : ι → ℝ)
    (t : ℝ) (ω₀ : Ω) : ℝ :=
  ∑ ω', NormedSpace.exp (t • M.tilted lam) ω' ω₀

/-- `Q(λ) = lim_{t → ∞} -(1/t) ln E_{ω₀}[exp(-∑_l λ_l G_l(t))]` (from any fixed initial state; its
existence and independence of the state are part of `Q_symm`). -/
noncomputable def SchnakenbergNetwork.Q (M : SchnakenbergNetwork Ω ι) (ω₀ : Ω) (lam : ι → ℝ) :
    ℝ :=
  limUnder atTop fun t : ℝ => -(1 / t) * Real.log (M.genFun lam t ω₀)

/-- **Legendre transform of `Q`.** `H(α) = Λ^*(-α)` for `Λ = -Q`, where
`Λ^*(x) = sup_y (⟨y, x⟩ - Λ(y))` is the extended-real Legendre transform on `ℝ^d`, `d = |ι|`, with
the chords numbered `0, …, d - 1`; equivalently `H(α) = sup_λ [Q(λ) - λ·α]`, in `[-∞, ∞]`. -/
noncomputable def SchnakenbergNetwork.H (M : SchnakenbergNetwork Ω ι) (ω₀ : Ω) (α : ι → ℝ) :
    EReal :=
  legendreTransform
    (fun y : EuclideanSpace ℝ (Fin (Fintype.card ι)) =>
      -((M.Q ω₀ fun l => y (Fintype.equivFin ι l) : ℝ) : EReal))
    (WithLp.toLp 2 fun i => -α ((Fintype.equivFin ι).symm i))

/-- **`H` as a supremum.** For every initial state `ω₀` and every `α`,
`H(α) = sup_λ [Q(λ) - λ·α]` in `[-∞, ∞]`, the supremum taken over all real `λ`. -/
theorem SchnakenbergNetwork.H_eq_iSup (M : SchnakenbergNetwork Ω ι) (ω₀ : Ω) (α : ι → ℝ) :
    M.H ω₀ α = ⨆ lam : ι → ℝ, ((M.Q ω₀ lam - ∑ l, lam l * α l : ℝ) : EReal) := by
  rw [SchnakenbergNetwork.H, legendreTransform_eq_iSup]
  set e := Fintype.equivFin ι
  let φ : (ι → ℝ) ≃ EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    { toFun := fun lam => WithLp.toLp 2 fun i => lam (e.symm i)
      invFun := fun y l => y (e l)
      left_inv := fun lam => by funext l; simp only [Equiv.symm_apply_apply]
      right_inv := fun y => by ext i; simp only [Equiv.apply_symm_apply] }
  rw [← φ.iSup_comp]
  congr 1
  funext lam
  have hQ : (fun l => (φ lam) (e l)) = lam := by
    funext l
    simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply, φ]
  have hinner : ⟪φ lam, WithLp.toLp 2 fun i => -α (e.symm i)⟫_ℝ = -∑ l, lam l * α l := by
    rw [PiLp.inner_apply]
    simp only [Equiv.coe_fn_mk, RCLike.inner_apply, conj_trivial, neg_mul,
      Finset.sum_neg_distrib, neg_inj, φ]
    exact (Equiv.sum_comp e.symm (fun l => α l * lam l)).trans
      (Finset.sum_congr rfl fun l _ => mul_comm _ _)
  rw [hQ, hinner, ← EReal.coe_neg, ← EReal.coe_sub]
  congr 1
  ring

section Helpers

/-- Continuous-time Fekete subadditivity lemma on `[0, ∞)`: if `f` is continuous on `[0, ∞)`,
subadditive on `[0, ∞)`, and satisfies `-c * t ≤ f t` for `t ≥ 0`, then `f t / t` converges to
`sInf {f t / t | 0 < t}` as `t → ∞`. -/
private lemma tendsto_div_of_subadditive_continuous {f : ℝ → ℝ} {c : ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hsub : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → f (s + t) ≤ f s + f t)
    (hlow : ∀ t, 0 ≤ t → -c * t ≤ f t) :
    ∃ L : ℝ, Tendsto (fun t : ℝ => f t / t) atTop (𝓝 L) := by
  let S : Set ℝ := {y | ∃ t : ℝ, 0 < t ∧ y = f t / t}
  have hSne : S.Nonempty := ⟨f 1 / 1, 1, one_pos, rfl⟩
  have hSbdd : BddBelow S := by
    refine ⟨-c, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [le_div_iff₀ ht]
    exact hlow t ht.le
  refine ⟨sInf S, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `a > 0` with `f a / a < sInf S + ε / 2`.
  have hlt : sInf S < sInf S + ε / 2 := by linarith
  obtain ⟨_, ⟨a, ha, rfl⟩, ha_lt⟩ := exists_lt_of_csInf_lt hSne hlt
  -- Bound `f` above on the compact interval `[0, a]`.
  have hcomp : IsCompact (Set.Icc (0 : ℝ) a) := isCompact_Icc
  have hcont_Icc : ContinuousOn f (Set.Icc 0 a) := hcont.mono (fun x hx => hx.1)
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image hcont_Icc
  -- Subadditivity for integer multiples `n * a`.
  have hmul : ∀ n : ℕ, 1 ≤ n → f ((n : ℝ) * a) ≤ (n : ℝ) * f a := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
        have h1 : 1 ≤ m + 1 := by omega
        have hstep := hsub (((m + 1 : ℕ) : ℝ) * a) (by positivity) a ha.le
        have hadd : (((m + 1 : ℕ) : ℝ) * a + a) = ((m + 2 : ℕ) : ℝ) * a := by
          push_cast; ring
        rw [hadd] at hstep
        have ihm := ih h1
        have hrhs : ((m + 2 : ℕ) : ℝ) * f a = ((m + 1 : ℕ) : ℝ) * f a + f a := by
          push_cast; ring
        linarith
  -- Choose `T` large enough that the remainder error is `< ε / 2`.
  let K : ℝ := |M| + a * |f a / a| + 1
  have hKpos : 0 < K := by positivity
  refine ⟨max (2 * a) (2 * K / ε + 1), fun t ht => ?_⟩
  have hta : 2 * a ≤ t := le_trans (le_max_left _ _) ht
  have htK : 2 * K / ε + 1 ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := by linarith
  -- Lower bound: `sInf S ≤ f t / t`.
  have hlb : sInf S ≤ f t / t := csInf_le hSbdd ⟨t, htpos, rfl⟩
  -- Upper bound via `t = n * a + r` with `n = ⌊t / a⌋ ≥ 2`, `r ∈ [0, a)`.
  set n : ℕ := Nat.floor (t / a)
  have hn_le : (n : ℝ) ≤ t / a := Nat.floor_le (by positivity)
  have hn_gt : t / a - 1 < (n : ℝ) := by
    have := Nat.lt_floor_add_one (t / a)
    linarith
  have hn1 : 1 ≤ n := by
    have h2 : (2 : ℝ) ≤ t / a := by rw [le_div_iff₀ ha]; linarith
    have h2n : 2 ≤ n := (Nat.le_floor_iff (by positivity)).mpr h2
    omega
  set r : ℝ := t - (n : ℝ) * a
  have hr0 : 0 ≤ r := by
    have : (n : ℝ) * a ≤ t := (le_div_iff₀ ha).mp hn_le
    linarith
  have hra : r ≤ a := by
    have : t - a < (n : ℝ) * a := by
      have h1 := mul_lt_mul_of_pos_right hn_gt ha
      rw [sub_mul, div_mul_cancel₀ _ ha.ne', one_mul] at h1
      exact h1
    linarith
  have hfr : f r ≤ M := hM ⟨r, ⟨hr0, hra⟩, rfl⟩
  have hft : f t ≤ (n : ℝ) * f a + M := by
    have h1 := hsub ((n : ℝ) * a) (by positivity) r hr0
    have h2 : (n : ℝ) * a + r = t := by ring
    rw [h2] at h1
    linarith [hmul n hn1]
  have hub : f t / t < sInf S + ε := by
    have hdiv : f t / t ≤ ((n : ℝ) * a / t) * (f a / a) + M / t := by
      rw [div_le_iff₀ htpos]
      have hcalc : (((n : ℝ) * a / t) * (f a / a) + M / t) * t = (n : ℝ) * f a + M := by
        field_simp [ha.ne', htpos.ne']
      linarith
    have hdiff : ((n : ℝ) * a / t) * (f a / a) - f a / a = -(r / t) * (f a / a) := by
      have hna : (n : ℝ) * a = t - r := by ring
      rw [hna]
      field_simp [htpos.ne']
      ring
    have herr : -(r / t) * (f a / a) + M / t ≤ K / t := by
      have h1 : -(r / t) * (f a / a) ≤ (a * |f a / a|) / t := by
        have hle1 : -(r / t) * (f a / a) ≤ |(r / t) * (f a / a)| := by
          simpa [neg_mul] using neg_le_abs ((r / t) * (f a / a))
        rw [abs_mul, abs_div, abs_of_nonneg hr0, abs_of_pos htpos] at hle1
        have hle2 : r / t * |f a / a| ≤ a / t * |f a / a| :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hra htpos.le) (abs_nonneg _)
        linarith [show a / t * |f a / a| = (a * |f a / a|) / t by ring]
      have h2 : M / t ≤ |M| / t := div_le_div_of_nonneg_right (le_abs_self M) htpos.le
      have h3 : (|M| + a * |f a / a|) / t ≤ K / t :=
        div_le_div_of_nonneg_right (by dsimp [K]; linarith) htpos.le
      linarith [show (|M| + a * |f a / a|) / t = |M| / t + (a * |f a / a|) / t by ring]
    have hKt : K / t < ε / 2 := by
      rw [div_lt_iff₀ htpos]
      have : 2 * K / ε < t := by linarith
      have h2 := mul_lt_mul_of_pos_right this hε
      rw [div_mul_cancel₀ _ hε.ne'] at h2
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma entry_nonneg_pow {B : Matrix Ω Ω ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    ∀ k : ℕ, ∀ i j, 0 ≤ (B ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih i u) (hB u j)

private lemma entry_pos_pow_of_walk {G : SimpleGraph Ω} {B : Matrix Ω Ω ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hBadj : ∀ u v, G.Adj u v → 0 < B v u)
    {u v : Ω} (p : G.Walk u v) : 0 < (B ^ p.length) v u := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil, pow_zero, Matrix.one_apply_eq]
    norm_num
  | @cons a b c hadj p' ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ, Matrix.mul_apply]
    refine lt_of_lt_of_le (mul_pos ih (hBadj a b hadj)) ?_
    exact Finset.single_le_sum (f := fun w => (B ^ p'.length) c w * B w a)
      (fun w _ => mul_nonneg (entry_nonneg_pow hB p'.length c w) (hB w a)) (Finset.mem_univ b)

open scoped Matrix.Norms.Operator in
private lemma exp_entry_eq_tsum (X : Matrix Ω Ω ℝ) (i j : Ω) :
    NormedSpace.exp X i j = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * (X ^ k) i j) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  let ev : Matrix Ω Ω ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ω => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ω => Ω → ℝ) i)
  have hsum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • X ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) X
  have hev := ev.map_tsum hsum
  have hev_apply : ∀ M : Matrix Ω Ω ℝ, ev M = M i j := fun _ => rfl
  simpa [hev_apply, smul_eq_mul] using hev

open scoped Matrix.Norms.Operator in
private lemma continuous_exp_smul_entry (A : Matrix Ω Ω ℝ) (i j : Ω) :
    Continuous (fun t : ℝ => NormedSpace.exp (t • A) i j) := by
  let ev : Matrix Ω Ω ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ω => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ω => Ω → ℝ) i)
  exact ev.continuous.comp
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))

private lemma exp_nonneg_of_nonneg {B : Matrix Ω Ω ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {t : ℝ} (ht : 0 ≤ t) (i j : Ω) : 0 ≤ NormedSpace.exp (t • B) i j := by
  rw [exp_entry_eq_tsum]
  refine tsum_nonneg fun k => ?_
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht k) (entry_nonneg_pow hB k i j))

open scoped Matrix.Norms.Operator in
private lemma exp_entry_ge_term {B : Matrix Ω Ω ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (i j : Ω) :
    (k.factorial : ℝ)⁻¹ * (t ^ k * (B ^ k) i j) ≤ NormedSpace.exp (t • B) i j := by
  rw [exp_entry_eq_tsum]
  have hsum : Summable (fun m : ℕ => (m.factorial : ℝ)⁻¹ * ((t • B) ^ m) i j) := by
    let ev : Matrix Ω Ω ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ω => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ω => Ω → ℝ) i)
    have h1 := ev.summable (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • B))
    have hev_apply : ∀ M : Matrix Ω Ω ℝ, ev M = M i j := fun _ => rfl
    simpa [hev_apply, smul_eq_mul] using h1
  have hle := hsum.le_tsum k fun m _ => by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht m) (entry_nonneg_pow hB m i j))
  simpa [smul_pow, Matrix.smul_apply, smul_eq_mul] using hle

private lemma exp_smul_one_eq (a : ℝ) :
    NormedSpace.exp (a • (1 : Matrix Ω Ω ℝ)) = Real.exp a • (1 : Matrix Ω Ω ℝ) := by
  ext i j
  rw [exp_entry_eq_tsum]
  simp only [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    congr 1
    ext k
    ring
  · simp [hij]

private lemma exp_shift_eq (A : Matrix Ω Ω ℝ) (c t : ℝ) :
    NormedSpace.exp (t • A) =
      Real.exp (-c * t) • NormedSpace.exp (t • (A + c • (1 : Matrix Ω Ω ℝ))) := by
  have hsplit : t • A = (-c * t) • (1 : Matrix Ω Ω ℝ) + t • (A + c • (1 : Matrix Ω Ω ℝ)) := by
    rw [smul_add, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-c * t) • (1 : Matrix Ω Ω ℝ)) (t • (A + c • (1 : Matrix Ω Ω ℝ))) := by
    simp [Commute, SemiconjBy]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_eq, smul_mul_assoc, one_mul]

private lemma exp_tilted_properties (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (lam : ι → ℝ) :
    (∀ t : ℝ, 0 ≤ t → ∀ i j, 0 ≤ NormedSpace.exp (t • M.tilted lam) i j) ∧
    (∀ t : ℝ, 0 < t → ∀ i j, 0 < NormedSpace.exp (t • M.tilted lam) i j) ∧
    ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i, Real.exp (-c * t) ≤ NormedSpace.exp (t • M.tilted lam) i i := by
  let A := M.tilted lam
  let c : ℝ := (∑ i : Ω, ∑ j : Ω, |A i j|) + 1
  have hcpos : 0 < c := by positivity
  let B : Matrix Ω Ω ℝ := A + c • 1
  have hB_nonneg : ∀ i j, 0 ≤ B i j := by
    intro i j
    simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hle : |A i i| ≤ ∑ a : Ω, ∑ b : Ω, |A a b| := by
        have h1 : |A i i| ≤ ∑ b : Ω, |A i b| :=
          Finset.single_le_sum (f := fun b : Ω => |A i b|)
            (fun b _ => abs_nonneg _) (Finset.mem_univ i)
        have h2 : ∑ b : Ω, |A i b| ≤ ∑ a : Ω, ∑ b : Ω, |A a b| :=
          Finset.single_le_sum (f := fun a : Ω => ∑ b : Ω, |A a b|)
            (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
        linarith
      linarith [neg_abs_le (A i i)]
    · simp only [hij, ↓reduceIte, mul_zero, add_zero, A, SchnakenbergNetwork.tilted]
      exact mul_nonneg (hM.nonneg j i) (Real.exp_nonneg _)
  have hB_adj : ∀ u v, M.T.Adj u v → 0 < B v u := by
    intro u v hadj
    have hne : v ≠ u := hadj.ne.symm
    have hBv : B v u = M.W u v * Real.exp (-∑ l, lam l * M.increment l u v) := by
      simp [B, A, SchnakenbergNetwork.tilted, Matrix.one_apply_ne hne, hne]
    rw [hBv]
    exact mul_pos (hM.tree_pos u v hadj) (Real.exp_pos _)
  refine ⟨?_, ?_, c, hcpos, ?_⟩
  · intro t ht i j
    rw [exp_shift_eq A c t, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_nonneg _) (exp_nonneg_of_nonneg hB_nonneg ht i j)
  · intro t ht i j
    rw [exp_shift_eq A c t, Matrix.smul_apply, smul_eq_mul]
    obtain ⟨p⟩ := hM.isTree.1 j i
    have hpow : 0 < (B ^ p.length) i j := entry_pos_pow_of_walk hB_nonneg hB_adj p
    have hge := exp_entry_ge_term hB_nonneg ht.le p.length i j
    have hterm : 0 < (p.length.factorial : ℝ)⁻¹ * (t ^ p.length * (B ^ p.length) i j) := by
      positivity
    exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le hterm hge)
  · intro t ht i
    rw [exp_shift_eq A c t, Matrix.smul_apply, smul_eq_mul]
    have hge := exp_entry_ge_term hB_nonneg ht 0 i i
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Matrix.one_apply_eq,
      mul_one] at hge
    nlinarith [Real.exp_pos (-c * t)]

private lemma exp_conj_diag (D : Ω → ℝ) (hD : ∀ ω, D ω ≠ 0) (X : Matrix Ω Ω ℝ) :
    NormedSpace.exp (Matrix.diagonal (fun ω => (D ω)⁻¹) * X * Matrix.diagonal D) =
      Matrix.diagonal (fun ω => (D ω)⁻¹) * NormedSpace.exp X * Matrix.diagonal D := by
  let P : Matrix Ω Ω ℝ := Matrix.diagonal D
  let Pinv : Matrix Ω Ω ℝ := Matrix.diagonal (fun ω => (D ω)⁻¹)
  have hPPinv : P * Pinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hD i)
    · rfl
  have hPinvP : Pinv * P = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (hD i)
    · rfl
  let u : (Matrix Ω Ω ℝ)ˣ := ⟨Pinv, P, hPinvP, hPPinv⟩
  exact Matrix.exp_units_conj u X

/-- Sum of log rate ratios along a walk in the spanning tree `M.T`. -/
private noncomputable def walkLogRatio (M : SchnakenbergNetwork Ω ι) {u v : Ω}
    (p : M.T.Walk u v) : ℝ :=
  (p.darts.map fun d => Real.log (M.W d.fst d.snd / M.W d.snd d.fst)).sum

private lemma walkLogRatio_append {Ω' ι' : Type*} (M : SchnakenbergNetwork Ω' ι') {u v w : Ω'}
    (p : M.T.Walk u v) (q : M.T.Walk v w) :
    walkLogRatio M (p.append q) = walkLogRatio M p + walkLogRatio M q := by
  simp [walkLogRatio, SimpleGraph.Walk.darts_append]

private lemma treePath_isPath {Ω' ι' : Type*} (M : SchnakenbergNetwork Ω' ι') (hT : M.T.IsTree)
    (u v : Ω') : (M.treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

private lemma treePath_unique {Ω' ι' : Type*} (M : SchnakenbergNetwork Ω' ι') (hT : M.T.IsTree)
    {u v : Ω'} (p : M.T.Walk u v) (hp : p.IsPath) : p = M.treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

private lemma tree_potential_adj {Ω' ι' : Type*}
    (M : SchnakenbergNetwork Ω' ι') (hM : M.Valid) (r u v : Ω')
    (hadj : M.T.Adj u v) :
    walkLogRatio M (M.treePath hM.isTree r v) - walkLogRatio M (M.treePath hM.isTree r u) =
      Real.log (M.W u v / M.W v u) := by
  classical
  have hT := hM.isTree
  let p := M.treePath hT r u
  let q := M.treePath hT r v
  have hp : p.IsPath := treePath_isPath M hT r u
  have hq : q.IsPath := treePath_isPath M hT r v
  have hstep : ∀ {a b : Ω'} (h : M.T.Adj a b),
      b ∉ (M.treePath hT r a).support →
      walkLogRatio M (M.treePath hT r b) - walkLogRatio M (M.treePath hT r a) =
        Real.log (M.W a b / M.W b a) := by
    intro a b hab hb_not
    let pa := M.treePath hT r a
    have hpa : pa.IsPath := treePath_isPath M hT r a
    let pb : M.T.Walk r b := pa.append (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil)
    have hpb : pb.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hsupp : pb.support = pa.support ++ [b] := by
        dsimp only [pb]
        rw [SimpleGraph.Walk.support_append]
        simp
      rw [hsupp, List.nodup_append]
      exact ⟨hpa.support_nodup, List.nodup_singleton b, fun x hx y hy => by
        rw [List.mem_singleton.mp hy]
        rintro rfl
        exact hb_not hx⟩
    have heq : pb = M.treePath hT r b := treePath_unique M hT pb hpb
    rw [← heq, walkLogRatio_append]
    simp [walkLogRatio, pa]
  by_cases hv : v ∈ p.support
  · -- Then `u ∉ q.support`, since `q` must equal the prefix `p.takeUntil v hv`.
    have hu_not : u ∉ q.support := by
      intro hu
      have htake : p.takeUntil v hv = q := treePath_unique M hT _ (hp.takeUntil hv)
      have hdrop : p = (p.takeUntil v hv).append (p.dropUntil v hv) :=
        (SimpleGraph.Walk.take_spec p hv).symm
      rw [htake] at hdrop
      have hlen_lt : q.length < p.length := by
        have hne : v ≠ u := hadj.ne.symm
        have hdrop_ne : (p.dropUntil v hv).length ≠ 0 := by
          intro h0
          exact hne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
        have hlen := congrArg SimpleGraph.Walk.length hdrop
        rw [SimpleGraph.Walk.length_append] at hlen
        omega
      -- `u` is the endpoint of `p`, so `u` appears at index `p.length` in `p.support`,
      -- while `u ∈ q.support` means `u` also appears at index `≤ q.length < p.length`.
      have hnd := hp.support_nodup
      rw [hdrop, SimpleGraph.Walk.support_append] at hnd
      have hu_tail : u ∈ (p.dropUntil v hv).support.tail := by
        cases hd : p.dropUntil v hv with
        | nil => exact absurd rfl hadj.ne.symm
        | cons _ w =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact SimpleGraph.Walk.end_mem_support w
      have hdisj := (List.nodup_append.mp hnd).2.2
      exact hdisj u hu u hu_tail rfl
    have hrev := hstep hadj.symm hu_not
    have hpos1 : 0 < M.W u v := hM.tree_pos u v hadj
    have hpos2 : 0 < M.W v u := hM.tree_pos v u hadj.symm
    have hlog_inv : Real.log (M.W v u / M.W u v) = -Real.log (M.W u v / M.W v u) := by
      rw [← Real.log_inv, inv_div]
    linarith
  · exact hstep hadj hv

private lemma walkLogRatio_eq_sub_potential {Ω' ι' : Type*}
    (M : SchnakenbergNetwork Ω' ι') (hM : M.Valid) (r : Ω')
    {u v : Ω'} (p : M.T.Walk u v) :
    walkLogRatio M p =
      walkLogRatio M (M.treePath hM.isTree r v) - walkLogRatio M (M.treePath hM.isTree r u) := by
  induction p with
  | nil => simp [walkLogRatio]
  | @cons a b c hadj p' ih =>
    have h1 := tree_potential_adj M hM r a b hadj
    have hcons : walkLogRatio M (SimpleGraph.Walk.cons hadj p') =
        Real.log (M.W a b / M.W b a) + walkLogRatio M p' := by
      simp [walkLogRatio]
    linarith

private lemma tilted_diag_similarity [Nonempty Ω] (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (lam : ι → ℝ) :
    let r : Ω := Classical.arbitrary Ω
    let U : Ω → ℝ := fun ω => walkLogRatio M (M.treePath hM.isTree r ω)
    let D : Ω → ℝ := fun ω => Real.exp (U ω)
    Matrix.diagonal (fun ω => (D ω)⁻¹) * M.tilted lam * Matrix.diagonal D =
      (M.tilted (fun l => M.affinity hM.isTree l - lam l))ᵀ := by
  intro r U D
  ext ω' ω
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    SchnakenbergNetwork.tilted]
  by_cases heq : ω' = ω
  · subst heq
    simp only [↓reduceIte]
    have hne : D ω' ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
  · have hne' : ω ≠ ω' := Ne.symm heq
    simp only [heq, hne', ↓reduceIte]
    by_cases hW : M.W ω ω' = 0
    · have hW' : M.W ω' ω = 0 := by
        by_contra hne0
        have hpos' : 0 < M.W ω' ω := lt_of_le_of_ne (hM.nonneg ω' ω) (Ne.symm hne0)
        have hpos : 0 < M.W ω ω' := (hM.pos_iff ω ω' hne').mpr hpos'
        linarith
      simp [hW, hW']
    · have hpos : 0 < M.W ω ω' := lt_of_le_of_ne (hM.nonneg ω ω') (Ne.symm hW)
      have hpos' : 0 < M.W ω' ω := (hM.pos_iff ω ω' hne').mp hpos
      have hinc_neg : ∀ l : ι, M.increment l ω' ω = -M.increment l ω ω' := by
        intro l
        simp only [SchnakenbergNetwork.increment]
        by_cases h1 : M.chord l = (ω, ω')
        · simp [h1, hne']
        · by_cases h2 : M.chord l = (ω', ω)
          · simp [h2, heq]
          · simp [h1, h2]
      have hsum_aff : ∑ l : ι, M.affinity hM.isTree l * M.increment l ω ω' =
          U ω - U ω' + Real.log (M.W ω ω' / M.W ω' ω) := by
        by_cases hadj : M.T.Adj ω ω'
        · have hinc0 : ∀ l : ι, M.increment l ω ω' = 0 := by
            intro l
            have hnot := (hM.chord_pos l).2.2
            simp only [SchnakenbergNetwork.increment]
            have h1 : M.chord l ≠ (ω, ω') := by
              intro h; rw [h] at hnot; exact hnot hadj
            have h2 : M.chord l ≠ (ω', ω) := by
              intro h; rw [h] at hnot; exact hnot hadj.symm
            simp [h1, h2]
          simp only [hinc0, mul_zero, Finset.sum_const_zero]
          have hpot := tree_potential_adj M hM r ω ω' hadj
          dsimp only [U]
          linarith
        · obtain ⟨⟨l₀, b₀⟩, hch, huniq⟩ := hM.chord_unique ω ω' hne' hpos hadj
          have hinc_other : ∀ l : ι, l ≠ l₀ → M.increment l ω ω' = 0 := by
            intro l hl
            simp only [SchnakenbergNetwork.increment]
            have h1 : M.chord l ≠ (ω, ω') := by
              intro h
              have := huniq (l, true) (by simpa using h)
              exact hl (congrArg Prod.fst this)
            have h2 : M.chord l ≠ (ω', ω) := by
              intro h
              have := huniq (l, false) (by simpa using h)
              exact hl (congrArg Prod.fst this)
            simp [h1, h2]
          rw [Finset.sum_eq_single l₀ (fun l _ hl => by rw [hinc_other l hl, mul_zero])
            (fun h => absurd (Finset.mem_univ l₀) h)]
          cases b₀
          · -- `M.chord l₀ = (ω', ω)`
            simp only [Bool.false_eq_true, ↓reduceIte] at hch
            have hinc : M.increment l₀ ω ω' = -1 := by
              simp only [SchnakenbergNetwork.increment, hch]
              have hne_pair : (ω', ω) ≠ (ω, ω') := fun h => heq (congrArg Prod.fst h)
              simp [hne_pair]
            rw [hinc, mul_neg_one, SchnakenbergNetwork.affinity, hch]
            have hpot := walkLogRatio_eq_sub_potential M hM r (M.treePath hM.isTree ω ω')
            have hlog_inv : Real.log (M.W ω' ω / M.W ω ω') = -Real.log (M.W ω ω' / M.W ω' ω) := by
              rw [← Real.log_inv, inv_div]
            dsimp only [U, walkLogRatio] at hpot ⊢
            linarith
          · -- `M.chord l₀ = (ω, ω')`
            simp only [↓reduceIte] at hch
            have hinc : M.increment l₀ ω ω' = 1 := by
              simp [SchnakenbergNetwork.increment, hch]
            rw [hinc, mul_one, SchnakenbergNetwork.affinity, hch]
            have hpot := walkLogRatio_eq_sub_potential M hM r (M.treePath hM.isTree ω' ω)
            dsimp only [U, walkLogRatio] at hpot ⊢
            linarith
      have hfactor : (D ω')⁻¹ * M.W ω ω' * D ω =
          M.W ω' ω * Real.exp (∑ l : ι, M.affinity hM.isTree l * M.increment l ω ω') := by
        rw [hsum_aff, Real.exp_add, Real.exp_log (div_pos hpos hpos'), Real.exp_sub]
        dsimp only [D]
        field_simp [(Real.exp_pos (U ω')).ne', hpos'.ne']
      have hexp_eq :
          Real.exp (-∑ l : ι, (M.affinity hM.isTree l - lam l) * M.increment l ω' ω) =
            Real.exp (∑ l : ι, M.affinity hM.isTree l * M.increment l ω ω') *
              Real.exp (-∑ l : ι, lam l * M.increment l ω ω') := by
        rw [← Real.exp_add]
        congr 1
        simp_rw [hinc_neg, mul_neg, Finset.sum_neg_distrib, neg_neg, sub_mul,
          Finset.sum_sub_distrib]
        ring
      rw [hexp_eq]
      calc (D ω')⁻¹ * (M.W ω ω' * Real.exp (-∑ l, lam l * M.increment l ω ω')) * D ω
          = ((D ω')⁻¹ * M.W ω ω' * D ω) * Real.exp (-∑ l, lam l * M.increment l ω ω') := by ring
        _ = M.W ω' ω * (Real.exp (∑ l, M.affinity hM.isTree l * M.increment l ω ω') *
              Real.exp (-∑ l, lam l * M.increment l ω ω')) := by rw [hfactor]; ring

end Helpers

/-- **Existence and symmetry of the current generating function** (Andrieux and Gaspard 2007,
equation (39) of arXiv:cond-mat/0512254): for a valid Schnakenberg network on a finite nonempty
state space with tree `T` (rates nonnegative, a jump allowed iff its reverse is, `T` a spanning tree
of allowed jumps, chords listing the remaining allowed edges once each) and every real `λ`, there is
`q` such that `-(1/t) ln E_{ω₀}[exp(-∑_l λ_l G_l(t))] → q` as `t → ∞` for every initial state `ω₀`;
and `Q(λ) = Q(𝒜 - λ)`, where `𝒜_l` is the affinity of the fundamental cycle of chord `l`.

Source: Andrieux and Gaspard (2007), arXiv:cond-mat/0512254, equation (39). -/
public theorem Q_symm [Nonempty Ω] (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (lam : ι → ℝ) :
    (∃ q : ℝ, ∀ ω₀, Tendsto (fun t : ℝ => -(1 / t) * Real.log (M.genFun lam t ω₀)) atTop
        (𝓝 q)) ∧
      ∀ ω₀, M.Q ω₀ lam = M.Q ω₀ (fun l => M.affinity hM.isTree l - lam l) := by
  -- Helper: for any tilt `μ`, the total matrix sum `S μ t = ∑ ω₀, M.genFun μ t ω₀` has a finite
  -- exponential growth rate `L μ`, and every initial state `ω₀` converges to `-L μ`.
  have hexists : ∀ μ : ι → ℝ,
      ∃ L : ℝ,
        Tendsto (fun t : ℝ => Real.log (∑ ω₀, M.genFun μ t ω₀) / t) atTop (𝓝 L) ∧
        ∀ ω₀ : Ω, Tendsto (fun t : ℝ => -(1 / t) * Real.log (M.genFun μ t ω₀)) atTop (𝓝 (-L)) := by
    intro μ
    obtain ⟨hnonneg, hpos, c, hcpos, hdiag⟩ := exp_tilted_properties M hM μ
    let S : ℝ → ℝ := fun t => ∑ ω₀ : Ω, M.genFun μ t ω₀
    have hS_ge : ∀ t, 0 ≤ t → Real.exp (-c * t) ≤ S t := by
      intro t ht
      let ω₀ : Ω := Classical.arbitrary Ω
      have h1 : Real.exp (-c * t) ≤ M.genFun μ t ω₀ :=
        le_trans (hdiag t ht ω₀)
          (Finset.single_le_sum (fun ω' _ => hnonneg t ht ω' ω₀) (Finset.mem_univ ω₀))
      exact le_trans h1
        (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hnonneg t ht v u)
          (Finset.mem_univ ω₀))
    have hS_pos : ∀ t, 0 ≤ t → 0 < S t := fun t ht => lt_of_lt_of_le (Real.exp_pos _) (hS_ge t ht)
    have hS_cont : Continuous S := by
      unfold S SchnakenbergNetwork.genFun
      have hsum_cont : ∀ (s : Finset Ω) (g : Ω → ℝ → ℝ),
          (∀ x ∈ s, Continuous (g x)) → Continuous (fun t => ∑ x ∈ s, g x t) := by
        intro s g hg
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hg a (Finset.mem_insert_self a s)).add
            (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))
      exact hsum_cont _ _ fun ω₀ _ =>
        hsum_cont _ _ fun ω' _ => continuous_exp_smul_entry (M.tilted μ) ω' ω₀
    have hf_cont : ContinuousOn (fun t => Real.log (S t)) (Set.Ici 0) :=
      fun t ht => (Real.continuousAt_log (hS_pos t ht).ne').comp_continuousWithinAt
        hS_cont.continuousAt.continuousWithinAt
    have hS_sub : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → S (s + t) ≤ S s * S t := by
      intro s hs t ht
      have hcomm : Commute (s • M.tilted μ) (t • M.tilted μ) :=
        ((Commute.refl (M.tilted μ)).smul_left s).smul_right t
      have hsemigroup : NormedSpace.exp ((s + t) • M.tilted μ) =
          NormedSpace.exp (s • M.tilted μ) * NormedSpace.exp (t • M.tilted μ) := by
        rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm]
      calc S (s + t)
          = ∑ ω₀ : Ω, ∑ ω' : Ω, ∑ u : Ω,
              NormedSpace.exp (s • M.tilted μ) ω' u * NormedSpace.exp (t • M.tilted μ) u ω₀ := by
            simp only [S, SchnakenbergNetwork.genFun, hsemigroup, Matrix.mul_apply]
        _ = ∑ u : Ω, (∑ ω' : Ω, NormedSpace.exp (s • M.tilted μ) ω' u) *
              (∑ ω₀ : Ω, NormedSpace.exp (t • M.tilted μ) u ω₀) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            trans (∑ ω' : Ω, ∑ u : Ω, ∑ ω₀ : Ω,
              NormedSpace.exp (s • M.tilted μ) ω' u * NormedSpace.exp (t • M.tilted μ) u ω₀)
            · refine Finset.sum_congr rfl fun ω' _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ ≤ ∑ u : Ω, (∑ ω' : Ω, NormedSpace.exp (s • M.tilted μ) ω' u) * S t := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_
              (Finset.sum_nonneg fun ω' _ => hnonneg s hs ω' u)
            calc ∑ ω₀ : Ω, NormedSpace.exp (t • M.tilted μ) u ω₀
                ≤ ∑ ω₀ : Ω, ∑ v : Ω, NormedSpace.exp (t • M.tilted μ) v ω₀ :=
                  Finset.sum_le_sum fun ω₀ _ =>
                    Finset.single_le_sum (fun v _ => hnonneg t ht v ω₀) (Finset.mem_univ u)
              _ = S t := rfl
        _ = S s * S t := by
            rw [← Finset.sum_mul]
            rfl
    have hf_sub : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
        Real.log (S (s + t)) ≤ Real.log (S s) + Real.log (S t) := by
      intro s hs t ht
      rw [← Real.log_mul (hS_pos s hs).ne' (hS_pos t ht).ne']
      exact Real.log_le_log (hS_pos (s + t) (add_nonneg hs ht)) (hS_sub s hs t ht)
    have hf_low : ∀ t, 0 ≤ t → -c * t ≤ Real.log (S t) := fun t ht => by
      rw [← Real.log_exp (-c * t)]
      exact Real.log_le_log (Real.exp_pos _) (hS_ge t ht)
    obtain ⟨L, hL⟩ := tendsto_div_of_subadditive_continuous hf_cont hf_sub hf_low
    refine ⟨L, hL, ?_⟩
    -- State independence: `ε * S (t - 1) ≤ M.genFun μ t ω₀ ≤ S t` for `t ≥ 1`.
    let ε : ℝ := (Finset.univ : Finset (Ω × Ω)).inf' Finset.univ_nonempty
      fun p => NormedSpace.exp ((1 : ℝ) • M.tilted μ) p.1 p.2
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro p _
      exact hpos 1 one_pos p.1 p.2
    intro ω₀
    have hle_S : ∀ t, 0 ≤ t → M.genFun μ t ω₀ ≤ S t := fun t ht =>
      Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hnonneg t ht v u)
        (Finset.mem_univ ω₀)
    have hge_S : ∀ t, 1 ≤ t → ε * S (t - 1) ≤ M.genFun μ t ω₀ := by
      intro t ht
      have ht1 : 0 ≤ t - 1 := by linarith
      have hcomm : Commute ((t - 1) • M.tilted μ) ((1 : ℝ) • M.tilted μ) :=
        ((Commute.refl (M.tilted μ)).smul_left (t - 1)).smul_right 1
      have hsemi : NormedSpace.exp (t • M.tilted μ) =
          NormedSpace.exp ((t - 1) • M.tilted μ) * NormedSpace.exp ((1 : ℝ) • M.tilted μ) := by
        calc NormedSpace.exp (t • M.tilted μ)
            = NormedSpace.exp (((t - 1) + 1) • M.tilted μ) := by ring_nf
          _ = NormedSpace.exp ((t - 1) • M.tilted μ) * NormedSpace.exp ((1 : ℝ) • M.tilted μ) := by
            rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm]
      calc ε * S (t - 1)
          = ∑ u : Ω, ∑ ω' : Ω, NormedSpace.exp ((t - 1) • M.tilted μ) ω' u * ε := by
            simp only [S, SchnakenbergNetwork.genFun, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ω' _ => mul_comm _ _
        _ ≤ ∑ u : Ω, ∑ ω' : Ω,
              NormedSpace.exp ((t - 1) • M.tilted μ) ω' u *
                NormedSpace.exp ((1 : ℝ) • M.tilted μ) u ω₀ := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun ω' _ =>
              mul_le_mul_of_nonneg_left ?_ (hnonneg (t - 1) ht1 ω' u)
            exact Finset.inf'_le (f := fun p : Ω × Ω =>
              NormedSpace.exp ((1 : ℝ) • M.tilted μ) p.1 p.2) (Finset.mem_univ (u, ω₀))
        _ = M.genFun μ t ω₀ := by
            simp only [SchnakenbergNetwork.genFun, hsemi, Matrix.mul_apply]
            exact Finset.sum_comm
    have hlow_lim : Tendsto (fun t : ℝ => -(1 / t) * Real.log (S t)) atTop (𝓝 (-L)) := by
      have h1 : Tendsto (fun t : ℝ => -(Real.log (S t) / t)) atTop (𝓝 (-L)) := hL.neg
      refine h1.congr fun t => ?_
      ring
    have hhigh_lim : Tendsto (fun t : ℝ => -(1 / t) * (Real.log ε + Real.log (S (t - 1))))
        atTop (𝓝 (-L)) := by
      have hshift : Tendsto (fun t : ℝ => t - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) tendsto_id
      have hL1 : Tendsto (fun t : ℝ => Real.log (S (t - 1)) / (t - 1)) atTop (𝓝 L) :=
        hL.comp hshift
      have hratio : Tendsto (fun t : ℝ => (t - 1) / t) atTop (𝓝 1) := by
        have h1 : Tendsto (fun t : ℝ => 1 - 1 / t) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']
      have hterm1 : Tendsto (fun t : ℝ => -(1 / t) * Real.log ε) atTop (𝓝 0) := by
        have h0 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
        simpa using (h0.neg).mul_const (Real.log ε)
      have hterm2 : Tendsto (fun t : ℝ => -(((t - 1) / t) * (Real.log (S (t - 1)) / (t - 1))))
          atTop (𝓝 (-L)) := by
        simpa using (hratio.mul hL1).neg
      have hsum := hterm1.add hterm2
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht1 : t - 1 ≠ 0 := by linarith
      have ht0 : t ≠ 0 := by linarith
      field_simp [ht1, ht0]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hgp : 0 < M.genFun μ t ω₀ :=
        lt_of_lt_of_le (mul_pos hε_pos (hS_pos (t - 1) (by linarith))) (hge_S t ht.le)
      have hlog := Real.log_le_log hgp (hle_S t (by linarith))
      have hneg : -(1 / t) ≤ 0 := by
        have : 0 < 1 / t := by positivity
        linarith
      exact mul_le_mul_of_nonpos_left hlog hneg
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hpos_eps : 0 < ε * S (t - 1) := mul_pos hε_pos (hS_pos (t - 1) (by linarith))
      have hlog := Real.log_le_log hpos_eps (hge_S t ht.le)
      rw [Real.log_mul hε_pos.ne' (hS_pos (t - 1) (by linarith)).ne'] at hlog
      have hneg : -(1 / t) ≤ 0 := by
        have : 0 < 1 / t := by positivity
        linarith
      exact mul_le_mul_of_nonpos_left hlog hneg
  -- Part 1: existence & state independence for `lam`.
  obtain ⟨L₁, hL₁_S, hL₁_all⟩ := hexists lam
  refine ⟨⟨-L₁, hL₁_all⟩, ?_⟩
  -- Part 2: symmetry `Q(λ) = Q(𝒜 - λ)` via diagonal similarity `D⁻¹ L_λ D = (L_{𝒜 - λ})ᵀ`.
  let lam' : ι → ℝ := fun l => M.affinity hM.isTree l - lam l
  obtain ⟨L₂, hL₂_S, hL₂_all⟩ := hexists lam'
  have hL_eq : L₁ = L₂ := by
    let r : Ω := Classical.arbitrary Ω
    let U : Ω → ℝ := fun ω => walkLogRatio M (M.treePath hM.isTree r ω)
    let D : Ω → ℝ := fun ω => Real.exp (U ω)
    have hD_pos : ∀ ω, 0 < D ω := fun ω => Real.exp_pos _
    have hsim := tilted_diag_similarity M hM lam
    have hexp_sim : ∀ t : ℝ,
        Matrix.diagonal (fun ω => (D ω)⁻¹) * NormedSpace.exp (t • M.tilted lam) *
          Matrix.diagonal D = (NormedSpace.exp (t • M.tilted lam'))ᵀ := by
      intro t
      rw [← Matrix.exp_transpose, Matrix.transpose_smul, ← hsim,
        ← exp_conj_diag D (fun ω => (hD_pos ω).ne')]
      congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul]
    let cmax : ℝ := (Finset.univ : Finset (Ω × Ω)).sup' Finset.univ_nonempty
      fun p => (D p.1)⁻¹ * D p.2
    let cmin : ℝ := (Finset.univ : Finset (Ω × Ω)).inf' Finset.univ_nonempty
      fun p => (D p.1)⁻¹ * D p.2
    have hcmin_pos : 0 < cmin := by
      rw [Finset.lt_inf'_iff]
      intro p _
      exact mul_pos (inv_pos.mpr (hD_pos p.1)) (hD_pos p.2)
    have hcmax_pos : 0 < cmax := by
      obtain ⟨ω₀⟩ := ‹Nonempty Ω›
      exact lt_of_lt_of_le hcmin_pos
        (le_trans (Finset.inf'_le (f := fun p : Ω × Ω => (D p.1)⁻¹ * D p.2)
            (Finset.mem_univ (ω₀, ω₀)))
          (Finset.le_sup' (f := fun p : Ω × Ω => (D p.1)⁻¹ * D p.2)
            (Finset.mem_univ (ω₀, ω₀))))
    obtain ⟨hnonneg₁, hpos₁, _, _, _⟩ := exp_tilted_properties M hM lam
    have hS_bounds : ∀ t, 0 < t →
        cmin * (∑ ω₀, M.genFun lam t ω₀) ≤ ∑ ω₀, M.genFun lam' t ω₀ ∧
        ∑ ω₀, M.genFun lam' t ω₀ ≤ cmax * (∑ ω₀, M.genFun lam t ω₀) := by
      intro t ht
      have hentry : ∀ ω' ω,
          NormedSpace.exp (t • M.tilted lam') ω ω' =
            ((D ω')⁻¹ * D ω) * NormedSpace.exp (t • M.tilted lam) ω' ω := by
        intro ω' ω
        have h := congrFun (congrFun (hexp_sim t) ω') ω
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] at h
        linarith [show (D ω')⁻¹ * NormedSpace.exp (t • M.tilted lam) ω' ω * D ω =
          ((D ω')⁻¹ * D ω) * NormedSpace.exp (t • M.tilted lam) ω' ω by ring]
      have hS2_eq : ∑ ω₀, M.genFun lam' t ω₀ =
          ∑ ω₀ : Ω, ∑ ω' : Ω, ((D ω')⁻¹ * D ω₀) * NormedSpace.exp (t • M.tilted lam) ω' ω₀ := by
        simp only [SchnakenbergNetwork.genFun]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω₀ _ => Finset.sum_congr rfl fun ω' _ => hentry ω' ω₀
      rw [hS2_eq]
      constructor
      · simp only [SchnakenbergNetwork.genFun, Finset.mul_sum]
        refine Finset.sum_le_sum fun ω₀ _ => Finset.sum_le_sum fun ω' _ =>
          mul_le_mul_of_nonneg_right ?_ (hnonneg₁ t ht.le ω' ω₀)
        exact Finset.inf'_le (f := fun p : Ω × Ω => (D p.1)⁻¹ * D p.2) (Finset.mem_univ (ω', ω₀))
      · simp only [SchnakenbergNetwork.genFun, Finset.mul_sum]
        refine Finset.sum_le_sum fun ω₀ _ => Finset.sum_le_sum fun ω' _ =>
          mul_le_mul_of_nonneg_right ?_ (hnonneg₁ t ht.le ω' ω₀)
        exact Finset.le_sup' (f := fun p : Ω × Ω => (D p.1)⁻¹ * D p.2) (Finset.mem_univ (ω', ω₀))
    have hS1_pos : ∀ t, 0 < t → 0 < ∑ ω₀, M.genFun lam t ω₀ := by
      intro t ht
      obtain ⟨ω₀⟩ := ‹Nonempty Ω›
      exact lt_of_lt_of_le (hpos₁ t ht ω₀ ω₀)
        (le_trans (Finset.single_le_sum (fun ω' _ => hnonneg₁ t ht.le ω' ω₀) (Finset.mem_univ ω₀))
          (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hnonneg₁ t ht.le v u)
            (Finset.mem_univ ω₀)))
    have hL2_eq_L1 :
        Tendsto (fun t : ℝ => Real.log (∑ ω₀, M.genFun lam' t ω₀) / t) atTop (𝓝 L₁) := by
      have hlow : Tendsto (fun t : ℝ => Real.log cmin / t + Real.log (∑ ω₀, M.genFun lam t ω₀) / t)
          atTop (𝓝 L₁) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).add hL₁_S
      have hhigh : Tendsto (fun t : ℝ => Real.log cmax / t + Real.log (∑ ω₀, M.genFun lam t ω₀) / t)
          atTop (𝓝 L₁) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).add hL₁_S
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hb := (hS_bounds t ht).1
        have hlog := Real.log_le_log (mul_pos hcmin_pos (hS1_pos t ht)) hb
        rw [Real.log_mul hcmin_pos.ne' (hS1_pos t ht).ne'] at hlog
        rw [← add_div]
        exact div_le_div_of_nonneg_right hlog ht.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hb := (hS_bounds t ht).2
        have hpos2 : 0 < ∑ ω₀, M.genFun lam' t ω₀ :=
          lt_of_lt_of_le (mul_pos hcmin_pos (hS1_pos t ht)) (hS_bounds t ht).1
        have hlog := Real.log_le_log hpos2 hb
        rw [Real.log_mul hcmax_pos.ne' (hS1_pos t ht).ne'] at hlog
        rw [← add_div]
        exact div_le_div_of_nonneg_right hlog ht.le
    exact tendsto_nhds_unique hL2_eq_L1 hL₂_S
  intro ω₀
  rw [SchnakenbergNetwork.Q, SchnakenbergNetwork.Q,
    (hL₁_all ω₀).limUnder_eq, (hL₂_all ω₀).limUnder_eq, hL_eq]

end WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
