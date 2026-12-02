/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Probability.LegendreTransform
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Analysis.Matrix.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential


/-!
# Schnakenberg networks and their tilted generators

Definitions of a Schnakenberg network, its standing assumptions, its cycle affinities, and its
current generating function, together with common convergence and affinity-reflected symmetry.

Sources: D. Andrieux and P. Gaspard, "Fluctuation theorem for currents and Schnakenberg network
theory", Journal of Statistical Physics 127 (2007) 107–131, arXiv:cond-mat/0512254; equation numbers
are those of the arXiv version (v3): equations (39), (72) and (73); J. Schnakenberg, "Network
theory of microscopic and macroscopic behavior of master equation systems", Reviews of Modern
Physics 48 (1976) 571–585.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

open Filter Topology MathlibExt.Probability.LegendreTransform
open scoped InnerProductSpace

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]

/-- A **Schnakenberg network** for a jump process on `Ω`: rates `W ω ω'` of the jumps `ω → ω'`,
a spanning tree `T` of the graph of allowed transitions, and the oriented chords `chord l`. -/
structure SchnakenbergNetwork (Ω ι : Type*) where
  /-- The rate `W(ω → ω')`. -/
  W : Ω → Ω → ℝ
  /-- The spanning tree. -/
  T : SimpleGraph Ω
  /-- The oriented chord `a_l → b_l`. -/
  chord : ι → Ω × Ω

/-- The **standing assumptions**: rates are nonnegative, a jump is allowed iff its reverse is,
`T` is a tree all of whose edges are allowed jumps, and the chords list every allowed edge
outside `T` exactly once, with one orientation. (A tree on all of `Ω` makes the allowed graph
connected, so the process is irreducible.) -/
structure SchnakenbergNetwork.Valid (M : SchnakenbergNetwork Ω ι) : Prop where
  /-- Rates are nonnegative. -/
  nonneg : ∀ ω ω', 0 ≤ M.W ω ω'
  /-- A jump is allowed iff its reverse is. -/
  pos_iff : ∀ ω ω', ω ≠ ω' → (0 < M.W ω ω' ↔ 0 < M.W ω' ω)
  /-- `T` is a tree. -/
  isTree : M.T.IsTree
  /-- Tree edges are allowed jumps. -/
  tree_pos : ∀ ω ω', M.T.Adj ω ω' → 0 < M.W ω ω'
  /-- Chords are allowed jumps outside the tree. -/
  chord_pos : ∀ l, (M.chord l).1 ≠ (M.chord l).2 ∧ 0 < M.W (M.chord l).1 (M.chord l).2 ∧
    ¬ M.T.Adj (M.chord l).1 (M.chord l).2
  /-- Every allowed edge outside the tree is exactly one chord, in one orientation. -/
  chord_unique : ∀ ω ω', ω ≠ ω' → 0 < M.W ω ω' → ¬ M.T.Adj ω ω' →
    ∃! p : ι × Bool, M.chord p.1 = (if p.2 then (ω, ω') else (ω', ω))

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

/-- The **current increment** `s_l(ω, ω')` of chord `l` for the jump `ω → ω'`. -/
def SchnakenbergNetwork.increment (M : SchnakenbergNetwork Ω ι) (l : ι) (ω ω' : Ω) : ℝ :=
  if M.chord l = (ω, ω') then 1 else if M.chord l = (ω', ω) then -1 else 0

/-- The **tilted generator** `L_λ`, acting on column vectors indexed by states:
`L_λ(ω', ω) = W(ω → ω') exp(-∑_l λ_l s_l(ω, ω'))` for `ω' ≠ ω`, and
`L_λ(ω, ω) = -∑_{ω' ≠ ω} W(ω → ω')`. -/
noncomputable def SchnakenbergNetwork.tilted (M : SchnakenbergNetwork Ω ι) (lam : ι → ℝ) :
    Matrix Ω Ω ℝ :=
  fun ω' ω => if ω' = ω then -∑ ω'' ∈ Finset.univ.erase ω, M.W ω ω''
    else M.W ω ω' * Real.exp (-∑ l, lam l * M.increment l ω ω')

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

open scoped Matrix
private theorem increment_reverse {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (l : ι) (u v : Ω) :
    M.increment l v u = -M.increment l u v := by
  have hne := (hM.chord_pos l).1
  by_cases h : M.chord l = (u, v)
  · have huv : u ≠ v := by simpa [h] using hne
    simp [SchnakenbergNetwork.increment, h, huv, huv.symm]
  · by_cases h' : M.chord l = (v, u)
    · have hvu : v ≠ u := by simpa [h'] using hne
      simp [SchnakenbergNetwork.increment, h', hvu, hvu.symm]
    · simp [SchnakenbergNetwork.increment, h, h']

private theorem shifted_nonneg {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (lam : ι → ℝ) :
    ∃ c : ℝ, 0 < c ∧ (∀ u v, 0 ≤ (M.tilted lam + c • (1 : Matrix Ω Ω ℝ)) u v) ∧
      ∀ u, 0 < (M.tilted lam + c • (1 : Matrix Ω Ω ℝ)) u u := by
  let d : Ω → ℝ := fun u => ∑ v ∈ Finset.univ.erase u, M.W u v
  have hd : ∀ u, 0 ≤ d u := fun u =>
    Finset.sum_nonneg fun v _ => hM.nonneg u v
  let c := 1 + ∑ u, d u
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun u _ => hd u)
  have hdc (u : Ω) : d u < c := by
    have h := Finset.single_le_sum (fun v _ => hd v) (Finset.mem_univ u)
    dsimp [c]
    linarith
  refine ⟨c, hc, ?_, ?_⟩
  · intro u v
    by_cases huv : u = v
    · subst v
      simpa [SchnakenbergNetwork.tilted, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, d, sub_eq_add_neg, add_comm] using (sub_nonneg.mpr (hdc u).le)
    · simp only [Matrix.add_apply, SchnakenbergNetwork.tilted,
        Matrix.smul_apply, Matrix.one_apply, ite_eq_right huv, smul_zero, add_zero]
      exact mul_nonneg (hM.nonneg v u) (Real.exp_pos _).le
  · intro u
    simpa [SchnakenbergNetwork.tilted, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, d, sub_eq_add_neg, add_comm] using (sub_pos.mpr (hdc u))

private theorem walk_pow_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℝ) (hA : ∀ u v, 0 ≤ A u v) (G : SimpleGraph Ω)
    (hedge : ∀ u v, G.Adj u v → 0 < A u v) {u v : Ω} (p : G.Walk u v) :
    0 < (A ^ p.length) u v := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (hedge u v h) ih)
      (Finset.single_le_sum
        (fun x _ => mul_nonneg (hA u x) (Matrix.pow_apply_nonneg hA _ x w))
        (Finset.mem_univ v))

private theorem exists_shift_irreducible {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (lam : ι → ℝ) :
    ∃ c : ℝ, 0 < c ∧ Matrix.IsIrreducible (M.tilted lam + c • (1 : Matrix Ω Ω ℝ)) := by
  obtain ⟨c, hc, hA, hdiag⟩ := shifted_nonneg M hM lam
  refine ⟨c, hc, (Matrix.isIrreducible_iff_exists_pow_pos hA).2 ?_⟩
  intro u v
  by_cases huv : u = v
  · subst v
    exact ⟨1, Nat.zero_lt_one, by simpa using hdiag u⟩
  · obtain ⟨p⟩ := hM.isTree.connected u v
    have hedges : ∀ a b, M.T.Adj a b →
        0 < (M.tilted lam + c • (1 : Matrix Ω Ω ℝ)) a b := by
      intro a b hab
      simp only [Matrix.add_apply, SchnakenbergNetwork.tilted,
        Matrix.smul_apply, Matrix.one_apply, ite_eq_right hab.ne, smul_zero, add_zero]
      exact mul_pos (hM.tree_pos b a hab.symm) (Real.exp_pos _)
    refine ⟨p.length, ?_, walk_pow_pos _ hA M.T hedges p⟩
    exact Nat.pos_of_ne_zero fun hp => huv (p.eq_of_length_eq_zero hp)

open scoped Matrix.Norms.Operator in
private theorem exp_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℝ) (hA : Matrix.IsIrreducible A) (t : ℝ) (ht : 0 < t) :
    ∀ u v, 0 < NormedSpace.exp (t • A) u v := by
  intro u v
  obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).1 hA u v
  have hnonneg : ∀ n : ℕ, 0 ≤ ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) u v := by
    intro n
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Matrix.pow_apply_nonneg (fun i j => mul_nonneg ht.le (hA.nonneg i j)) n u v)
  have hterm : 0 < ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) u v := by
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      (mul_pos (pow_pos ht _) hn)
  have hs := Pi.hasSum.mp
    (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)) u) v
  exact (lt_of_lt_of_le hterm
    (hs.summable.le_tsum n (fun m _ => hnonneg m))).trans_eq hs.tsum_eq

private theorem gelfandRadius_pos_of_isUnit {A : Type*} [NormedRing A] [NormOneClass A]
    (a : A) (ha : IsUnit a) : 0 < gelfandRadius a := by
  obtain ⟨u, rfl⟩ := ha
  have hc : Commute (u : A) ((u⁻¹ : Aˣ) : A) := by simp [Commute, SemiconjBy]
  have h := hc.gelfandRadius_mul_le
  simp only [Units.mul_inv, gelfandRadius_one] at h
  by_contra! hle
  have hprod := mul_nonpos_of_nonpos_of_nonneg hle
    (gelfandRadius_nonneg ((u⁻¹ : Aˣ) : A))
  linarith

private theorem log_norm_pow_tendsto {A : Type*} [NormedRing A] [NormOneClass A] [Nontrivial A]
    (a : A) (ha : IsUnit a) :
    Tendsto (fun n : ℕ => Real.log ‖a ^ n‖ / (n : ℝ)) atTop
      (𝓝 (Real.log (gelfandRadius a))) := by
  have h := (tendsto_gelfandRadius a).log (gelfandRadius_pos_of_isUnit a ha).ne'
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Real.log_rpow (norm_pos_iff.mpr (ha.pow n).ne_zero)]
  exact mul_comm _ _ |>.trans (div_eq_mul_inv _ _).symm

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem exp_shift {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℝ) (c : ℝ) :
    NormedSpace.exp (A + c • (1 : Matrix Ω Ω ℝ)) = Real.exp c • NormedSpace.exp A := by
  have hscalar : NormedSpace.exp (c • (1 : Matrix Ω Ω ℝ)) =
      Real.exp c • (1 : Matrix Ω Ω ℝ) := by
    simpa only [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix Ω Ω ℝ) c).symm
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right c), hscalar,
    mul_smul_comm, mul_one]

private theorem norm_exp_le_exp_norm {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (a : A) :
    ‖NormedSpace.exp a‖ ≤ Real.exp ‖a‖ := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a
  have hsreal := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖a‖
  have hterm (n : ℕ) : ‖(n.factorial : ℝ)⁻¹ • a ^ n‖ ≤
      (n.factorial : ℝ)⁻¹ • ‖a‖ ^ n := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc
    ‖NormedSpace.exp a‖ = ‖∑' n : ℕ, (n.factorial : ℝ)⁻¹ • a ^ n‖ :=
      congrArg norm hs.tsum_eq.symm
    _ ≤ ∑' n : ℕ, ‖(n.factorial : ℝ)⁻¹ • a ^ n‖ := norm_tsum_le_tsum_norm
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) a)
    _ ≤ ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • ‖a‖ ^ n :=
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) a).tsum_le_tsum hterm hsreal.summable
    _ = Real.exp ‖a‖ := hsreal.tsum_eq.trans (congrFun Real.exp_eq_exp_ℝ ‖a‖).symm

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem norm_exp_compare {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (A : Matrix Ω Ω ℝ) (s t : ℝ) :
    ‖NormedSpace.exp (s • A)‖ ≤
      Real.exp (|s - t| * ‖A‖) * ‖NormedSpace.exp (t • A)‖ := by
  have heq : (s - t) • A + t • A = s • A := by
    rw [← add_smul]
    congr 1
    ring
  have he : NormedSpace.exp (s • A) =
      NormedSpace.exp ((s - t) • A) * NormedSpace.exp (t • A) := by
    rw [← heq]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left (s - t)).smul_right t)
  calc
    ‖NormedSpace.exp (s • A)‖ =
        ‖NormedSpace.exp ((s - t) • A) * NormedSpace.exp (t • A)‖ := congrArg norm he
    _ ≤ ‖NormedSpace.exp ((s - t) • A)‖ * ‖NormedSpace.exp (t • A)‖ := norm_mul_le _ _
    _ ≤ Real.exp ‖(s - t) • A‖ * ‖NormedSpace.exp (t • A)‖ :=
      mul_le_mul_of_nonneg_right (norm_exp_le_exp_norm _) (norm_nonneg _)
    _ = Real.exp (|s - t| * ‖A‖) * ‖NormedSpace.exp (t • A)‖ := by
      rw [norm_smul, Real.norm_eq_abs]

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem log_norm_exp_compare {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (A : Matrix Ω Ω ℝ) (s t : ℝ) :
    |Real.log ‖NormedSpace.exp (s • A)‖ - Real.log ‖NormedSpace.exp (t • A)‖| ≤
      |s - t| * ‖A‖ := by
  have hpos (x : ℝ) : 0 < ‖NormedSpace.exp (x • A)‖ :=
    norm_pos_iff.mpr (Matrix.isUnit_exp _).ne_zero
  have hbound (x y : ℝ) : Real.log ‖NormedSpace.exp (x • A)‖ ≤
      |x - y| * ‖A‖ + Real.log ‖NormedSpace.exp (y • A)‖ := by
    have h := Real.log_le_log (hpos x) (norm_exp_compare A x y)
    rwa [Real.log_mul (Real.exp_pos _).ne' (hpos y).ne', Real.log_exp] at h
  have hst := hbound s t
  have hts := hbound t s
  rw [abs_sub_comm t s] at hts
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem log_norm_exp_tendsto {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (A : Matrix Ω Ω ℝ) :
    Tendsto (fun t : ℝ => Real.log ‖NormedSpace.exp (t • A)‖ / t) atTop
      (𝓝 (Real.log (gelfandRadius (NormedSpace.exp A)))) := by
  have hn : Tendsto (fun n : ℕ => Real.log ‖NormedSpace.exp ((n : ℝ) • A)‖ / (n : ℝ))
      atTop (𝓝 (Real.log (gelfandRadius (NormedSpace.exp A)))) := by
    simpa only [Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul] using
      log_norm_pow_tendsto (NormedSpace.exp A) (Matrix.isUnit_exp A)
  have hf : Tendsto
      (fun t : ℝ => Real.log ‖NormedSpace.exp ((Nat.floor t : ℝ) • A)‖ / t)
      atTop (𝓝 (Real.log (gelfandRadius (NormedSpace.exp A)))) := by
    have h := (hn.comp tendsto_nat_floor_atTop).mul
      (tendsto_nat_floor_div_atTop (R := ℝ))
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hn0 : (Nat.floor t : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr ht.le).ne'
    dsimp only [Function.comp_apply]
    field_simp
  have hc : Tendsto (fun t : ℝ => ‖A‖ / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hf.sub hc)
    (by simpa using hf.add hc)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have h := (log_norm_exp_compare A t (Nat.floor t)).trans
      (mul_le_mul_of_nonneg_right (Nat.abs_sub_floor_le (by linarith : 0 ≤ t)) (norm_nonneg A))
    rw [one_mul, abs_le] at h
    have ht0 : 0 < t := by linarith
    rw [← sub_div]
    apply (div_le_div_iff_of_pos_right ht0).2
    linarith [h.1]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have h := (log_norm_exp_compare A t (Nat.floor t)).trans
      (mul_le_mul_of_nonneg_right (Nat.abs_sub_floor_le (by linarith : 0 ≤ t)) (norm_nonneg A))
    rw [one_mul, abs_le] at h
    have ht0 : 0 < t := by linarith
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right ht0).2
    linarith [h.2]

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem tilted_exp_pos {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (lam : ι → ℝ) (t : ℝ) (ht : 0 < t) :
    ∀ u v, 0 < NormedSpace.exp (t • M.tilted lam) u v := by
  obtain ⟨c, _, hA⟩ := exists_shift_irreducible M hM lam
  have heq : NormedSpace.exp (t • (M.tilted lam + c • (1 : Matrix Ω Ω ℝ))) =
      Real.exp (t * c) • NormedSpace.exp (t • M.tilted lam) := by
    rw [smul_add, smul_smul]
    exact exp_shift _ _
  intro u v
  have hpos := exp_pos _ hA t ht u v
  have hentry := congrArg (fun B : Matrix Ω Ω ℝ => B u v) heq
  have hp : 0 < Real.exp (t * c) * NormedSpace.exp (t • M.tilted lam) u v :=
    hpos.trans_eq (by simpa only [Matrix.smul_apply, smul_eq_mul] using hentry)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hp

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem norm_le_of_row_sum_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Matrix Ω Ω ℝ) (hB : ∀ u v, 0 ≤ B u v) (C : ℝ) (hC : 0 ≤ C)
    (hrows : ∀ u, ∑ v, B u v ≤ C) : ‖B‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  apply le_trans (b := (C.toNNReal : ℝ)) ?_ (Real.toNNReal_of_nonneg hC).le
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro u _
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_sum, coe_nnNorm, Real.toNNReal_of_nonneg hC]
  change (∑ v, ‖B u v‖) ≤ C
  simpa only [Real.norm_of_nonneg (hB u _)] using hrows u

private noncomputable def treePotential {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree) (r v : Ω) : ℝ :=
  ((M.treePath hT r v).darts.map fun d => Real.log (M.W d.fst d.snd / M.W d.snd d.fst)).sum

private theorem treePotential_adj {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree) (r u v : Ω) (huv : M.T.Adj u v) :
    Real.log (M.W u v / M.W v u) = treePotential M hT r v - treePotential M hT r u := by
  have hp := (hT.existsUnique_path r u).choose_spec.1
  have hq := (hT.existsUnique_path r v).choose_spec.1
  change (M.treePath hT r u).IsPath at hp
  change (M.treePath hT r v).IsPath at hq
  by_cases hu : u ∈ (M.treePath hT r v).support
  · have heq := hT.isAcyclic.path_concat hp hq huv hu
    have hsum : treePotential M hT r v =
        treePotential M hT r u + Real.log (M.W u v / M.W v u) := by
      dsimp only [treePotential]
      rw [heq]
      simp
    linarith
  · have hv := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq huv hu
    have heq := hT.isAcyclic.path_concat hq hp huv.symm hv
    have hsum : treePotential M hT r u =
        treePotential M hT r v + Real.log (M.W v u / M.W u v) := by
      dsimp only [treePotential]
      rw [heq]
      simp
    have hlog : Real.log (M.W v u / M.W u v) = -Real.log (M.W u v / M.W v u) := by
      rw [← inv_div, Real.log_inv]
    rw [hlog] at hsum
    linarith

private theorem tree_walk_sum {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree) (r : Ω) {u v : Ω} (p : M.T.Walk u v) :
    (p.darts.map fun d => Real.log (M.W d.fst d.snd / M.W d.snd d.fst)).sum =
      treePotential M hT r v - treePotential M hT r u := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
    rw [ih, treePotential_adj M hT r u v huv]
    ring

private theorem affinity_treePotential {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree) (r : Ω) (l : ι) :
    M.affinity hT l = Real.log (M.W (M.chord l).1 (M.chord l).2 /
      M.W (M.chord l).2 (M.chord l).1) + treePotential M hT r (M.chord l).1 -
        treePotential M hT r (M.chord l).2 := by
  rw [SchnakenbergNetwork.affinity, tree_walk_sum M hT r]
  ring

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem column_exp_bounds {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (A : Matrix Ω Ω ℝ) (hpos : ∀ t : ℝ, 0 < t → ∀ u v, 0 < NormedSpace.exp (t • A) u v)
    (v : Ω) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖NormedSpace.exp (t • A)‖ ≤ C * (∑ u, NormedSpace.exp (t • A) u v) ∧
      (∑ u, NormedSpace.exp (t • A) u v) ≤ C * ‖NormedSpace.exp (t • A)‖ := by
  have hnon : ∀ t : ℝ, 0 ≤ t → ∀ u v, 0 ≤ NormedSpace.exp (t • A) u v := by
    intro t ht u v
    rcases eq_or_lt_of_le ht with rfl | ht
    · simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · exact (hpos t ht u v).le
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun j : Ω => NormedSpace.exp A j v) Finset.univ_nonempty
  let m := NormedSpace.exp A j v
  have hm : 0 < m := by simpa only [one_smul] using hpos 1 zero_lt_one j v
  have hmle (u : Ω) : m ≤ NormedSpace.exp A u v := hj u (Finset.mem_univ u)
  let C := max (Real.exp ‖A‖ / m) (Fintype.card Ω : ℝ)
  have hC : 0 < C := lt_of_lt_of_le (div_pos (Real.exp_pos _) hm) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro t ht
  let B := NormedSpace.exp (t • A)
  let P := NormedSpace.exp ((t - 1) • A)
  let s := ∑ u, B u v
  have hB : ∀ u w, 0 ≤ B u w := hnon t (by linarith)
  have hP : ∀ u w, 0 ≤ P u w := hnon (t - 1) (by linarith)
  have hs : 0 ≤ s := Finset.sum_nonneg fun u _ => hB u v
  have heq : B = P * NormedSpace.exp A := by
    have htime : (t - 1) • A + A = t • A := by
      conv_lhs => rhs; rw [← one_smul ℝ A]
      rw [← add_smul]
      congr 1
      ring
    dsimp only [B, P]
    rw [← htime]
    exact Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left (t - 1))
  have hrows (u : Ω) : ∑ w, P u w ≤ s / m := by
    apply (le_div_iff₀ hm).2
    calc
      (∑ w, P u w) * m = ∑ w, P u w * m := Finset.sum_mul _ _ _
      _ ≤ ∑ w, P u w * NormedSpace.exp A w v := Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (hmle w) (hP u w)
      _ = B u v := by rw [heq, Matrix.mul_apply]
      _ ≤ s := Finset.single_le_sum (fun w _ => hB w v) (Finset.mem_univ u)
  have hnormP : ‖P‖ ≤ s / m := norm_le_of_row_sum_le P hP _ (div_nonneg hs hm.le) hrows
  have hnorm : ‖B‖ ≤ Real.exp ‖A‖ * ‖P‖ := by
    have h := norm_exp_compare A t (t - 1)
    have htime : |t - (t - 1)| = 1 := by ring_nf; norm_num
    simpa only [htime, one_mul] using h
  constructor
  · calc
      ‖B‖ ≤ Real.exp ‖A‖ * (s / m) := hnorm.trans
        (mul_le_mul_of_nonneg_left hnormP (Real.exp_pos _).le)
      _ = (Real.exp ‖A‖ / m) * s := by ring
      _ ≤ C * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs
  · calc
      s ≤ ∑ u : Ω, ‖B‖ := Finset.sum_le_sum fun u _ =>
        (le_abs_self (B u v)).trans (Matrix.norm_apply_le_linfty_opNorm B u v)
      _ = (Fintype.card Ω : ℝ) * ‖B‖ := by simp
      _ ≤ C * ‖B‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem column_log_exp_tendsto {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (A : Matrix Ω Ω ℝ) (hpos : ∀ t : ℝ, 0 < t → ∀ u v, 0 < NormedSpace.exp (t • A) u v)
    (v : Ω) : Tendsto (fun t : ℝ => Real.log (∑ u, NormedSpace.exp (t • A) u v) / t) atTop
      (𝓝 (Real.log (gelfandRadius (NormedSpace.exp A)))) := by
  obtain ⟨C, hC, hbounds⟩ := column_exp_bounds A hpos v
  have hn := log_norm_exp_tendsto A
  have hc : Tendsto (fun t : ℝ => Real.log C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlogs (t : ℝ) (ht : 1 ≤ t) :
      Real.log ‖NormedSpace.exp (t • A)‖ - Real.log C ≤
        Real.log (∑ u, NormedSpace.exp (t • A) u v) ∧
      Real.log (∑ u, NormedSpace.exp (t • A) u v) ≤
        Real.log ‖NormedSpace.exp (t • A)‖ + Real.log C := by
    have ht0 : 0 < t := by linarith
    have hs : 0 < ∑ u, NormedSpace.exp (t • A) u v :=
      Finset.sum_pos (fun u _ => hpos t ht0 u v) Finset.univ_nonempty
    have hnorm : 0 < ‖NormedSpace.exp (t • A)‖ :=
      norm_pos_iff.mpr (Matrix.isUnit_exp _).ne_zero
    have hl := Real.log_le_log hnorm (hbounds t ht).1
    have hu := Real.log_le_log hs (hbounds t ht).2
    rw [Real.log_mul hC.ne' hs.ne'] at hl
    rw [Real.log_mul hC.ne' hnorm.ne'] at hu
    exact ⟨by linarith, by linarith⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hn.sub hc)
    (by simpa using hn.add hc)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [← sub_div]
    exact (div_le_div_iff_of_pos_right (by linarith : 0 < t)).2 (hlogs t ht).1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [← add_div]
    exact (div_le_div_iff_of_pos_right (by linarith : 0 < t)).2 (hlogs t ht).2

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem genFun_growth {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    [Nonempty Ω] (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (lam : ι → ℝ) (v : Ω) :
    Tendsto (fun t : ℝ => -(1 / t) * Real.log (M.genFun lam t v)) atTop
      (𝓝 (-Real.log (gelfandRadius (NormedSpace.exp (M.tilted lam))))) := by
  have h := (column_log_exp_tendsto (M.tilted lam) (tilted_exp_pos M hM lam) v).neg
  apply h.congr
  intro t
  dsimp only [SchnakenbergNetwork.genFun]
  ring

private theorem sum_increment_chord {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (f : ι → ℝ) (l : ι) :
    (∑ k, f k * M.increment k (M.chord l).1 (M.chord l).2) = f l := by
  classical
  let a := (M.chord l).1
  let b := (M.chord l).2
  have huniq := hM.chord_unique a b (hM.chord_pos l).1
    (hM.chord_pos l).2.1 (hM.chord_pos l).2.2
  have hf (k : ι) (h : M.chord k = (a, b)) : k = l := by
    have heq : (k, true) = (l, true) := huniq.unique (by simpa using h) (by simp [a, b])
    exact congrArg Prod.fst heq
  have hr (k : ι) (h : M.chord k = (b, a)) : False := by
    have heq : (k, false) = (l, true) := huniq.unique (by simpa using h) (by simp [a, b])
    exact Bool.noConfusion (congrArg Prod.snd heq)
  calc
    (∑ k, f k * M.increment k a b) = f l * M.increment l a b := by
      apply Finset.sum_eq_single l
      · intro k _ hkl
        have hfk : ¬M.chord k = (a, b) := fun h => hkl (hf k h)
        have hrk : ¬M.chord k = (b, a) := hr k
        simp [SchnakenbergNetwork.increment, hfk, hrk]
      · simp
    _ = f l := by simp [SchnakenbergNetwork.increment, a, b]

private theorem increment_tree {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (l : ι) (u v : Ω) (huv : M.T.Adj u v) :
    M.increment l u v = 0 := by
  have hf : ¬M.chord l = (u, v) := by
    intro h
    exact (hM.chord_pos l).2.2 (by simpa [h] using huv)
  have hr : ¬M.chord l = (v, u) := by
    intro h
    exact (hM.chord_pos l).2.2 (by simpa [h] using huv.symm)
  simp [SchnakenbergNetwork.increment, hf, hr]

private theorem log_rate_affinity {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (r u v : Ω) (huv : u ≠ v)
    (hpos : 0 < M.W u v) :
    Real.log (M.W u v / M.W v u) = treePotential M hM.isTree r v -
      treePotential M hM.isTree r u + ∑ l, M.affinity hM.isTree l * M.increment l u v := by
  by_cases ht : M.T.Adj u v
  · simp only [increment_tree M hM _ u v ht, mul_zero, Finset.sum_const_zero, add_zero]
    exact treePotential_adj M hM.isTree r u v ht
  · obtain ⟨⟨l, b⟩, hl, _⟩ := hM.chord_unique u v huv hpos ht
    cases b
    · simp at hl
      have ha := affinity_treePotential M hM.isTree r l
      have hs := sum_increment_chord M hM (M.affinity hM.isTree) l
      simp only [hl] at ha hs
      have hsum : (∑ l, M.affinity hM.isTree l * M.increment l u v) =
          -(∑ l, M.affinity hM.isTree l * M.increment l v u) := by
        simp_rw [increment_reverse M hM _ v u, mul_neg, Finset.sum_neg_distrib]
      have hlog : Real.log (M.W v u / M.W u v) = -Real.log (M.W u v / M.W v u) := by
        rw [← inv_div, Real.log_inv]
      rw [hs] at hsum
      rw [hlog] at ha
      linarith
    · simp at hl
      have ha := affinity_treePotential M hM.isTree r l
      have hs := sum_increment_chord M hM (M.affinity hM.isTree) l
      simp only [hl] at ha hs
      rw [hs]
      linarith

private noncomputable def potentialUnit {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree) (r : Ω) : (Matrix Ω Ω ℝ)ˣ where
  val := Matrix.diagonal fun u => Real.exp (treePotential M hT r u)
  inv := Matrix.diagonal fun u => Real.exp (-treePotential M hT r u)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst v
      simp [Real.exp_neg, (Real.exp_pos _).ne']
    · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst v
      simp [Real.exp_neg, (Real.exp_pos _).ne']
    · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]

private theorem reflected_tilted_entry {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (r : Ω) (lam : ι → ℝ) (u v : Ω) :
    M.tilted (fun l => M.affinity hM.isTree l - lam l) u v =
      Real.exp (treePotential M hM.isTree r u) * M.tilted lam v u *
        Real.exp (-treePotential M hM.isTree r v) := by
  by_cases huv : u = v
  · subst v
    simp only [SchnakenbergNetwork.tilted, ite_eq_left]
    rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]
    simp
  · have hsum : -(∑ l, (M.affinity hM.isTree l - lam l) * M.increment l v u) =
        (∑ l, M.affinity hM.isTree l * M.increment l u v) -
          (∑ l, lam l * M.increment l u v) := by
      simp_rw [increment_reverse M hM _ u v, sub_mul, mul_neg, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib]
      ring
    have hvu : v ≠ u := Ne.symm huv
    simp only [SchnakenbergNetwork.tilted, ite_eq_right huv, ite_eq_right hvu, hsum]
    rcases eq_or_lt_of_le (hM.nonneg u v) with hzero | hpos
    · have hrev : M.W v u = 0 := by
        have hnot : ¬0 < M.W v u := fun h => hzero.not_lt
          ((hM.pos_iff u v huv).2 h)
        exact le_antisymm (le_of_not_gt hnot) (hM.nonneg v u)
      simp [← hzero, hrev]
    · have hrev := (hM.pos_iff u v huv).1 hpos
      have hlog := log_rate_affinity M hM r u v huv hpos
      have hrate : M.W u v = M.W v u * Real.exp
          (treePotential M hM.isTree r v - treePotential M hM.isTree r u +
            ∑ l, M.affinity hM.isTree l * M.increment l u v) := by
        have h := congrArg Real.exp hlog
        rw [Real.exp_log (div_pos hpos hrev)] at h
        exact ((div_eq_iff hrev.ne').1 h).trans (mul_comm _ _)
      have hexp : Real.exp (treePotential M hM.isTree r u) *
          Real.exp (treePotential M hM.isTree r v - treePotential M hM.isTree r u +
            ∑ l, M.affinity hM.isTree l * M.increment l u v) *
          Real.exp (-(∑ l, lam l * M.increment l u v)) *
          Real.exp (-treePotential M hM.isTree r v) =
          Real.exp ((∑ l, M.affinity hM.isTree l * M.increment l u v) -
            ∑ l, lam l * M.increment l u v) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hrate]
      calc
        _ = M.W v u * (Real.exp (treePotential M hM.isTree r u) *
            Real.exp (treePotential M hM.isTree r v - treePotential M hM.isTree r u +
              ∑ l, M.affinity hM.isTree l * M.increment l u v) *
            Real.exp (-(∑ l, lam l * M.increment l u v)) *
            Real.exp (-treePotential M hM.isTree r v)) := by rw [hexp]
        _ = _ := by ring

private theorem reflected_tilted_conj {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (r : Ω) (lam : ι → ℝ) :
    M.tilted (fun l => M.affinity hM.isTree l - lam l) =
      (potentialUnit M hM.isTree r : Matrix Ω Ω ℝ) * (M.tilted lam)ᵀ *
        ((potentialUnit M hM.isTree r)⁻¹ : (Matrix Ω Ω ℝ)ˣ) := by
  ext u v
  change M.tilted (fun l => M.affinity hM.isTree l - lam l) u v =
    ((Matrix.diagonal fun u => Real.exp (treePotential M hM.isTree r u)) *
      (M.tilted lam)ᵀ * (Matrix.diagonal fun u => Real.exp (-treePotential M hM.isTree r u))) u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  exact reflected_tilted_entry M hM r lam u v

open scoped Matrix.Norms.Operator in
private theorem norm_transpose_le_card {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Matrix Ω Ω ℝ) (hB : ∀ u v, 0 ≤ B u v) :
    ‖Bᵀ‖ ≤ (Fintype.card Ω : ℝ) * ‖B‖ := by
  apply norm_le_of_row_sum_le Bᵀ (fun u v => hB v u) _ (by positivity)
  intro u
  calc
    (∑ v, Bᵀ u v) ≤ ∑ v : Ω, ‖B‖ := Finset.sum_le_sum fun v _ =>
      (le_abs_self (B v u)).trans (Matrix.norm_apply_le_linfty_opNorm B v u)
    _ = (Fintype.card Ω : ℝ) * ‖B‖ := by simp

open scoped Matrix.Norms.Operator in
private theorem gelfandRadius_transpose_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Matrix Ω Ω ℝ) (hB : ∀ u v, 0 ≤ B u v) :
    gelfandRadius Bᵀ = gelfandRadius B := by
  have hT : ∀ u v, 0 ≤ Bᵀ u v := fun u v => hB v u
  apply le_antisymm
  · apply gelfandRadius_le_of_norm_pow_le (Fintype.card Ω : ℝ)
    intro n
    rw [← Matrix.transpose_pow]
    exact norm_transpose_le_card _ (Matrix.pow_apply_nonneg hB n)
  · apply gelfandRadius_le_of_norm_pow_le (Fintype.card Ω : ℝ)
    intro n
    have h := norm_transpose_le_card (Bᵀ ^ n) (Matrix.pow_apply_nonneg hT n)
    simpa only [← Matrix.transpose_pow, Matrix.transpose_transpose] using h

open scoped Matrix.Norms.Operator in
private theorem gelfandRadius_units_conj {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (U : (Matrix Ω Ω ℝ)ˣ) (B : Matrix Ω Ω ℝ) :
    gelfandRadius ((U : Matrix Ω Ω ℝ) * B * ((U⁻¹ : (Matrix Ω Ω ℝ)ˣ) : Matrix Ω Ω ℝ)) =
      gelfandRadius B := by
  calc
    _ = gelfandRadius ((U : Matrix Ω Ω ℝ) *
        (B * ((U⁻¹ : (Matrix Ω Ω ℝ)ˣ) : Matrix Ω Ω ℝ))) := by rw [Matrix.mul_assoc]
    _ = gelfandRadius ((B * ((U⁻¹ : (Matrix Ω Ω ℝ)ˣ) : Matrix Ω Ω ℝ)) *
        (U : Matrix Ω Ω ℝ)) := Matrix.gelfandRadius_mul_comm _ _
    _ = gelfandRadius B := by simp [Matrix.mul_assoc]

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem reflected_growthRadius {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (r : Ω) (lam : ι → ℝ) :
    gelfandRadius (NormedSpace.exp (M.tilted (fun l => M.affinity hM.isTree l - lam l))) =
      gelfandRadius (NormedSpace.exp (M.tilted lam)) := by
  rw [reflected_tilted_conj M hM r lam, Matrix.exp_units_conj,
    gelfandRadius_units_conj, Matrix.exp_transpose]
  apply gelfandRadius_transpose_nonneg
  intro u v
  have h : 0 < NormedSpace.exp (M.tilted lam) u v := by
    simpa only [one_smul] using tilted_exp_pos M hM lam 1 zero_lt_one u v
  exact h.le

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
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
      ∀ ω₀, M.Q ω₀ lam = M.Q ω₀ (fun l => M.affinity hM.isTree l - lam l)
    := by
  constructor
  · exact ⟨-Real.log (gelfandRadius (NormedSpace.exp (M.tilted lam))), genFun_growth M hM lam⟩
  · intro ω₀
    rw [SchnakenbergNetwork.Q, SchnakenbergNetwork.Q, (genFun_growth M hM lam ω₀).limUnder_eq,
      (genFun_growth M hM (fun l => M.affinity hM.isTree l - lam l) ω₀).limUnder_eq,
      reflected_growthRadius M hM ω₀ lam]

end WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
