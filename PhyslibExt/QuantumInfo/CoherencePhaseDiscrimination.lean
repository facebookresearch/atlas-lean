/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Fourier.ZMod
import MathlibExt.Analysis.Convex.ConicDuality

/-!
# Robustness of coherence and phase discrimination

## i. A diagonal majorant and a correlation matrix

The minimum noise weight taking a state to the incoherent states is one less than the least
trace of a diagonal operator dominating the state. Conic duality supplies a positive witness
with unit diagonal attaining the same trace pairing.

## ii. Operational meaning

Incoherent probes cannot distinguish the phases. For the uniform clock phases, a covariant
measurement constructed from the witness attains the optimal advantage of a given probe.
-/

noncomputable section
open Matrix Set
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace
namespace PhyslibExt.QuantumInfo.CoherencePhaseDiscrimination

variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Hermitian matrices with their real trace pairing. -/
private abbrev H (n : Type*) := HermitianMat n ℂ
/-- Delete the off-diagonal entries. -/
private def Δ : H n →ₗ[ℝ] H n where
  toFun X := HermitianMat.diagonal ℂ (fun i ↦ (X.mat i i).re)
  map_add' := by
    intro X Y; simp only [HermitianMat.mat_add, Matrix.add_apply,
      Complex.add_re, HermitianMat.diagonal_add_apply]
  map_smul' := by
    intro r X; apply HermitianMat.ext; simp only [HermitianMat.mat_smul, HermitianMat.diagonal_mat]
    ext i j; by_cases e : i = j <;> simp [e, Complex.real_smul, Complex.mul_re]
omit [Fintype n] in
private lemma delta_mat (X : H n) : (Δ X).mat = diagonal X.mat.diag := by
  apply congrArg diagonal; funext i; exact Complex.conj_eq_iff_re.mp (congrFun₂ X.H.eq i i)
omit [Fintype n] in
private lemma delta_fix (X : H n) : Δ X = X ↔ ∀ i j, i ≠ j → X.mat i j = 0 := by
  constructor
  · intro eq i j hn; rw [← eq, delta_mat, Matrix.diagonal_apply_ne _ hn]
  · intro h; apply HermitianMat.ext; rw [delta_mat]; ext i j; by_cases e : i = j
    · subst j; simp
    · rw [Matrix.diagonal_apply_ne _ e]; exact (h i j e).symm
private lemma delta_trace (X : H n) : (Δ X).trace = X.trace := by
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.trace_eq_re_trace, delta_mat]
  simp [Matrix.trace]
private lemma delta_adj (X : H n) : Δ.adjoint X = Δ X := by
  apply ext_inner_left ℝ; intro Y
  rw [LinearMap.adjoint_inner_right, HermitianMat.inner_eq_re_trace,
    HermitianMat.inner_eq_re_trace, delta_mat, delta_mat]
  simp [Matrix.trace, Matrix.diagonal_mul, Matrix.mul_diagonal]
/-- The positive cone is self-dual in the real trace pairing. -/
private def cone (n : Type*) [Fintype n] [DecidableEq n] : ProperCone ℝ (H n) :=
  ProperCone.innerDual {X : H n | 0 ≤ X}
private lemma mem_cone (X : H n) : X ∈ cone n ↔ 0 ≤ X := by
  change (∀ ⦃Y : H n⦄, 0 ≤ Y → 0 ≤ inner ℝ Y X) ↔ 0 ≤ X; constructor
  · intro h; apply (HermitianMat.nonneg_iff_inner_nonneg X).2; intro Y hY
    rw [real_inner_comm]; exact h hY
  · intro h Y hY; exact HermitianMat.inner_ge_zero hY h
private lemma dual_cone (X : H n) : X ∈ ProperCone.innerDual (cone n : Set (H n)) ↔ 0 ≤ X := by
  rw [show (cone n : Set (H n)) = {Y | 0 ≤ Y} from Set.ext mem_cone]; exact mem_cone X
private lemma strict : (1 : H n) ∈ interior (cone n : Set (H n)) := by
  apply mem_interior_iff_mem_nhds.mpr; apply Metric.mem_nhds_iff.mpr; refine ⟨1, zero_lt_one, ?_⟩
  intro Z hz; apply (mem_cone Z).2; change dist Z 1 < 1 at hz; rw [dist_eq_norm] at hz
  let D := 1 - Z; have le := (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff D.H 1).mp
    (fun i ↦ (le_abs_self _).trans ((D.eigenvalue_norm_le i).trans
      (by simpa [D, norm_sub_rev] using hz.le)))
  simp only [one_smul] at le; change 1 - Z ≤ 1 at le; simpa using sub_nonneg.mpr le
/-- The correlation matrices, with diagonal exactly one. -/
private def fiber (n : Type*) [DecidableEq n] := {X : H n | 0 ≤ X ∧ Δ X = 1}
omit [Fintype n] in
private lemma compact_fiber [Finite n] : IsCompact (fiber n) := by
  classical
  let _ := Fintype.ofFinite n
  let t : ℝ := Fintype.card n
  have eq : fiber n = Icc 0 (t • 1) ∩ {X | Δ X = 1} := by
    ext X; constructor
    · rintro ⟨h, hd⟩; refine ⟨⟨h, ?_⟩, hd⟩
      have tr : X.trace = t := by rw [← delta_trace, hd]; simp [t]
      simpa only [tr] using HermitianMat.le_trace_smul_one h
    · rintro ⟨⟨h, _⟩, hd⟩; exact ⟨h, hd⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq Δ.continuous_of_finiteDimensional continuous_const)
private lemma optimal_pair (ρ : MState n) : ∃ (X D : H n), 0 ≤ X ∧ Δ X = 1 ∧ Δ D = D ∧ ρ.M ≤ D ∧
    inner ℝ ρ.M X = D.trace ∧ ∀ T : H n, Δ T = T → ρ.M ≤ T → D.trace ≤ T.trace := by
  -- The correlation fiber has interior-feasible point I. Its equality multiplier gives the
  -- diagonal majorant; the sign is reversed because the conic theorem minimizes.
  let C := cone n; let f (X : H n) := inner ℝ ρ.M X
  have h1 : Δ (1 : H n) = 1 := (delta_fix _).2 (fun _ _ h ↦ Matrix.one_apply_ne h)
  obtain ⟨X, hX, hbest⟩ := compact_fiber.exists_isMaxOn
    (show (fiber n).Nonempty from ⟨1, zero_le_one, h1⟩)
    (continuous_const.inner continuous_id).continuousOn (f := f)
  let p := f X; let P : Set (H n) := {X | X ∈ C ∧ Δ X = 1}
  have eq : P = fiber n := by ext Y; exact and_congr_left fun _ ↦ mem_cone Y
  obtain ⟨weak, strong⟩ := MathlibExt.Analysis.Convex.ConicDuality.conic_weak_and_strong_duality
    C Δ (1 : H n) (-ρ.M)
  have glb : IsGLB ((fun Z ↦ inner ℝ (-ρ.M) Z) '' P) (-p) := by
    apply IsLeast.isGLB; refine ⟨⟨X, eq.symm ▸ hX, by simp [p, f]⟩, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩; rw [eq] at hZ; simpa [p, f] using neg_le_neg (hbest hZ)
  obtain ⟨⟨y, hy, hyval⟩, _⟩ := strong (-p) glb ⟨1, strict, h1⟩
  have get (v : H n) :
      -ρ.M - Δ.adjoint (-v) ∈ ProperCone.innerDual (C : Set (H n)) ↔ ρ.M ≤ Δ v := by
    rw [dual_cone, LinearMap.map_neg, delta_adj, show - ρ.M- -Δ v = Δ v - ρ.M by abel, sub_nonneg]
  let T := -y; let D := Δ T
  have hD : ρ.M ≤ D := (get T).mp (by dsimp only [T]; rw [neg_neg]; exact hy)
  have hd : Δ D = D := (delta_fix _).2 (fun i j e ↦ by
    dsimp only [D]; rw [delta_mat, Matrix.diagonal_apply_ne _ e])
  have val : D.trace = p := by
    change inner ℝ 1 y = -p at hyval; rw [HermitianMat.one_inner] at hyval
    simp [D, T, delta_trace, hyval]
  refine ⟨X, D, hX.1, hX.2, hd, hD, val.symm, ?_⟩; intro A ha hρ
  have w := weak X (show X ∈ P from eq.symm ▸ hX) (-A) ((get A).mpr (ha.symm ▸ hρ))
  rw [HermitianMat.one_inner, HermitianMat.trace_neg, HermitianMat.inner_neg_left] at w
  rw [val]; exact neg_le_neg_iff.mp w

/-- **Feasible noise weights for coherence robustness.** A weight $s\ge0$ is feasible if there
exists a density state $\tau$ such that $(\rho+s\tau)/(1+s)$ is diagonal in the reference basis.
The noise state need not itself be diagonal.

Source: C. Napoli et al., *Robustness of Coherence: An Operational and Observable Measure of
Quantum Coherence*, Phys. Rev. Lett. 116 (2016), 150502,
[DOI](https://doi.org/10.1103/PhysRevLett.116.150502), read in
[arXiv:1601.03781v2, (1)–(2), p. 2](https://arxiv.org/pdf/1601.03781v2#page=2). -/
@[expose] public def noiseWeights (ρ : MState n) : Set ℝ := {s | 0 ≤ s ∧ ∃ τ δ : MState n,
  (∀ i j, i ≠ j → δ.m i j = 0) ∧ ρ.M + s • τ.M = (1 + s) • δ.M}
/-- **Robustness of coherence.** The infimum of the feasible noise weights for the given state.

Source: Napoli et al., Phys. Rev. Lett. 116 (2016), 150502,
[DOI](https://doi.org/10.1103/PhysRevLett.116.150502), read in
[arXiv:1601.03781v2, (1)–(2), p. 2](https://arxiv.org/pdf/1601.03781v2#page=2). -/
@[expose] public def robustness (ρ : MState n) := sInf (noiseWeights ρ)
private lemma majorant (ρ : MState n) {s : ℝ} (h : s ∈ noiseWeights ρ) :
    ∃ D : H n, Δ D = D ∧ ρ.M ≤ D ∧ D.trace = 1 + s := by
  obtain ⟨hs, τ, δ, hd, he⟩ := h; refine ⟨(1 + s) • δ.M, ?_, ?_, ?_⟩
  · rw [map_smul, (delta_fix _).2 hd]
  · rw [← he]; exact le_add_of_nonneg_right (smul_nonneg hs τ.nonneg)
  · simp [HermitianMat.trace_smul, δ.tr]
private lemma of_majorant (ρ : MState n) (D : H n) (hd : Δ D = D) (dom : ρ.M ≤ D) :
    D.trace - 1 ∈ noiseWeights ρ := by
  let t := D.trace; have hp := ρ.nonneg.trans dom
  have ht : 1 ≤ t := by
    have h := HermitianMat.trace_nonneg (sub_nonneg.mpr dom)
    rw [HermitianMat.trace_sub, ρ.tr] at h; exact sub_nonneg.mp h
  have pos : 0 < t := by linarith
  let δ : MState n := ⟨t⁻¹ • D, smul_nonneg (inv_nonneg.mpr pos.le) hp, by
    rw [HermitianMat.trace_smul]; change t⁻¹ * t = 1; simp [pos.ne']⟩
  have diag : Δ δ.M = δ.M := by change Δ (t⁻¹ • D) = _; rw [map_smul, hd]
  have scale : t • δ.M = D := by
    change t • (t⁻¹ • D) = _; rw [smul_smul, mul_inv_cancel₀ pos.ne', one_smul]
  let R := D - ρ.M; have hr : 0 ≤ R := sub_nonneg.mpr dom
  have tr : R.trace = t - 1 := by rw [HermitianMat.trace_sub, ρ.tr]
  refine ⟨sub_nonneg.mpr ht, ?_⟩
  by_cases z : t = 1
  · have tz : R.trace = 0 := tr.trans (by rw [z, sub_self])
    have le := HermitianMat.le_trace_smul_one hr
    rw [tz, zero_smul] at le; have rr : D = ρ.M := sub_eq_zero.mp (le_antisymm le hr)
    refine ⟨ρ, δ, (delta_fix _).1 diag, ?_⟩; change ρ.M + (t - 1) • ρ.M = (1 + (t - 1)) • δ.M
    rw [z, sub_self, zero_smul, add_zero, add_zero, one_smul]
    rw [z, one_smul, rr] at scale; exact scale.symm
  · let τ : MState n := ⟨(t - 1)⁻¹ • R, smul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht)) hr, by
      rw [HermitianMat.trace_smul, tr]; exact inv_mul_cancel₀ (sub_ne_zero.mpr z)⟩
    refine ⟨τ, δ, (delta_fix _).1 diag, ?_⟩
    change ρ.M + (t - 1) • ((t - 1)⁻¹ • R) = (1 + (t - 1)) • δ.M
    rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr z), one_smul,
      show 1 + (t - 1) = t by ring, scale]
    dsimp [R]; abel
private lemma robust_pair (ρ : MState n) : ∃ (X D : H n), 0 ≤ X ∧ Δ X = 1 ∧ Δ D = D ∧ ρ.M ≤ D ∧
    inner ℝ ρ.M X = D.trace ∧ D.trace = 1 + robustness ρ ∧
    IsLeast (noiseWeights ρ) (robustness ρ) := by
  obtain ⟨X, D, hX, dx, dd, dom, val, lo⟩ := optimal_pair ρ
  have min : IsLeast (noiseWeights ρ) (D.trace - 1) := by
    refine ⟨of_majorant ρ D dd dom, ?_⟩; intro s hs
    obtain ⟨T, hd, hT, ht⟩ := majorant ρ hs; have z := lo T hd hT; linarith
  have eq : robustness ρ = D.trace - 1 := min.csInf_eq
  exact ⟨X, D, hX, dx, dd, dom, val, by rw [eq]; ring, eq.symm ▸ min⟩

variable {d : ℕ} [NeZero d]
/-- Clock unitary associated to an arbitrary phase on the unit circle. -/
private abbrev clock (z : Circle) : Matrix (Fin d) (Fin d) ℂ := diagonal (fun j ↦ (z : ℂ) ^ j.val)
omit [NeZero d] in
private lemma clock_unitary (z : Circle) : (clock (d := d) z)ᴴ * clock z = 1 := by
  rw [clock, diagonal_conjTranspose, diagonal_mul_diagonal]; ext i j; by_cases e : i = j
  · subst j; simp [← mul_pow, RCLike.star_def, Complex.conj_mul', Circle.norm_coe]
  · simp [e]
omit [NeZero d] in
private lemma fixed {X : H (Fin d)} (h : Δ X = X) (z : Circle) : X.conj (clock z) = X := by
  apply HermitianMat.ext; rw [HermitianMat.conj_apply_mat]
  have e := congrArg HermitianMat.mat h; rw [delta_mat] at e
  conv_lhs => rw [← e, clock, diagonal_mul_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← e]; apply congrArg diagonal; funext i
  simp [Matrix.diag, ← mul_assoc, ← mul_pow, RCLike.star_def, Complex.mul_conj',
    Circle.norm_coe, mul_comm]
/-- **Phase-game score.** On label $k$, the phase $z_k$ acts on basis vector $|j\rangle$ by
multiplication by $z_k^j$. The average success probability is the prior-weighted Born probability
of reporting the correct label with the supplied POVM.

Source: C. Napoli et al., *Robustness of Coherence: An Operational and Observable Measure of
Quantum Coherence*, Phys. Rev. Lett. 116 (2016), 150502,
[DOI](https://doi.org/10.1103/PhysRevLett.116.150502), read in
[arXiv:1601.03781v2, phase game, pp. 3–4](https://arxiv.org/pdf/1601.03781v2#page=4). -/
@[expose] public def phaseScore {m : ℕ} (p : ProbDistribution (Fin m)) (z : Fin m → Circle)
    (ρ : MState (Fin d)) (M : POVM (Fin m) (Fin d)) : ℝ :=
  ∑ k, (p k : ℝ) * inner ℝ (M.mats k) (ρ.M.conj (diagonal (fun j : Fin d ↦ (z k : ℂ) ^ j.val)))
/-- **Best phase-game success.** Optimize the score over all measurements of the phase-encoded
probe, not only projective or Fourier measurements.

Source: Napoli et al., Phys. Rev. Lett. 116 (2016), 150502,
[DOI](https://doi.org/10.1103/PhysRevLett.116.150502), read in
[arXiv:1601.03781v2, phase-game objective, p. 4](https://arxiv.org/pdf/1601.03781v2#page=4). -/
@[expose] public def bestSuccess {m : ℕ} (p : ProbDistribution (Fin m)) (z : Fin m → Circle)
    (ρ : MState (Fin d)) := sSup (Set.range (phaseScore p z ρ))
/-- Always report label k. -/
private def guess {m : ℕ} (k : Fin m) : POVM (Fin m) (Fin d) where
  mats j := if j = k then 1 else 0
  nonneg j := by split_ifs <;> simp
  normalized := by simp
omit [NeZero d] in
private lemma best_attained {m : ℕ} [NeZero m] (p : ProbDistribution (Fin m)) (z : Fin m → Circle)
    (ρ : MState (Fin d)) : IsGreatest (Set.range (phaseScore p z ρ)) (bestSuccess p z ρ) := by
  let S : Set (Fin m → H (Fin d)) := (Set.univ.pi (fun _ ↦ Icc 0 1)) ∩ {F|∑ i, F i = 1}
  have compact : IsCompact S :=
    (isCompact_univ_pi (fun _ ↦ isCompact_Icc)).inter_right
      (isClosed_eq (continuous_finsetSum _ (fun i _ ↦ continuous_apply i)) continuous_const)
  have mem (M : POVM (Fin m) (Fin d)) : M.mats ∈ S := by
    refine ⟨fun i _ ↦ ⟨M.nonneg i, ?_⟩, M.normalized⟩
    rw [← M.normalized]; exact Finset.single_le_sum (fun j _ ↦ M.nonneg j) (Finset.mem_univ i)
  let f (F : Fin m → H (Fin d)) := ∑ k, (p k : ℝ) * inner ℝ (F k) (ρ.M.conj (clock (z k)))
  have cont : Continuous f := by dsimp only [f]; fun_prop
  obtain ⟨E, hE, hm⟩ := compact.exists_isMaxOn ⟨_, mem (guess 0)⟩ cont.continuousOn
  let M : POVM (Fin m) (Fin d) := ⟨E, fun i ↦ (hE.1 i (Set.mem_univ _)).1, hE.2⟩
  have best : IsGreatest (Set.range (phaseScore p z ρ)) (f E) := by
    refine ⟨⟨M, rfl⟩, ?_⟩; rintro _ ⟨N, rfl⟩; exact hm (mem N)
  rwa [bestSuccess, best.csSup_eq]
private lemma prior_max_pos {m : ℕ} [NeZero m] (p : ProbDistribution (Fin m)) :
    0 < Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (p j : ℝ)) := by
  by_contra! h
  have z (i) : (p i : ℝ) = 0 :=
    le_antisymm ((Finset.le_sup' _ (Finset.mem_univ i)).trans h) (p i).2.1
  have t := p.normalized; simp [z] at t
omit [NeZero d] in
private lemma upper_score {m : ℕ} [NeZero m] (p : ProbDistribution (Fin m)) (z : Fin m → Circle)
    (ρ : MState (Fin d)) (D : H (Fin d)) (hd : Δ D = D) (dom : ρ.M ≤ D) (M : POVM (Fin m) (Fin d)) :
    phaseScore p z ρ M ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (p j : ℝ)) * D.trace := by
  let q := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (p j : ℝ)); have hD := ρ.nonneg.trans dom
  calc _ ≤ ∑ k, q * inner ℝ (M.mats k) D := by
             apply Finset.sum_le_sum; intro k _
             have le := HermitianMat.inner_mono (M.nonneg k)
               (HermitianMat.conj_mono (M := clock (z k)) dom)
             rw [fixed hd] at le
             exact mul_le_mul (Finset.le_sup' (fun j ↦ (p j : ℝ)) (Finset.mem_univ k)) le
               (HermitianMat.inner_ge_zero (M.nonneg k) (HermitianMat.conj_nonneg _ ρ.nonneg))
               (prior_max_pos p).le
       _ = _ := by rw [← Finset.mul_sum, ← sum_inner, M.normalized, HermitianMat.one_inner]
omit [NeZero d] in
/-- **Incoherent benchmark.** Every diagonal density matrix has optimal success equal to the
largest prior probability, so maximizing over incoherent probes does not change this value.

Source: Napoli et al., Phys. Rev. Lett. 116 (2016), 150502,
[DOI](https://doi.org/10.1103/PhysRevLett.116.150502), read in
[arXiv:1601.03781v2, p. 4, before (11)](https://arxiv.org/pdf/1601.03781v2#page=4). -/
public lemma diagonal_bestSuccess {m : ℕ} [NeZero m] (p : ProbDistribution (Fin m))
    (z : Fin m → Circle)
    (δ : MState (Fin d)) (hδ : ∀ i j, i ≠ j → δ.m i j = 0) :
    bestSuccess p z δ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (p j : ℝ)) := by
  obtain ⟨⟨M, hM⟩, hi⟩ := best_attained p z δ
  have hd := (delta_fix δ.M).2 hδ; have up := upper_score p z δ _ hd le_rfl M
  rw [δ.tr, mul_one, hM] at up; apply le_antisymm up
  obtain ⟨k, _, eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ (p j : ℝ))
  have g := hi (Set.mem_range_self (guess (d := d) k)); rw [eq]
  have fe (i) : δ.M.conj (clock (z i)) = δ.M := fixed hd _
  change (∑ i, (p i : ℝ) * inner ℝ ((guess k).mats i) (δ.M.conj (clock (z i)))) ≤ _ at g
  have ev (j) : inner ℝ ((guess (d := d) k).mats j) δ.M = if j = k then 1 else 0 := by
    change inner ℝ (if j = k then 1 else 0) δ.M = _
    split_ifs <;> simp [HermitianMat.one_inner, δ.tr]
  simpa only [fe, ev, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    using g

/-- **Equally spaced clock phases.** Label $k$ corresponds to the phase $2\pi k/d$.

Source: Napoli et al., Phys. Rev. Lett. 116 (2016), 150502,
[DOI](https://doi.org/10.1103/PhysRevLett.116.150502), read in
[arXiv:1601.03781v2, immediately after (11), p. 4](https://arxiv.org/pdf/1601.03781v2#page=4). -/
@[expose] public def clockPhases (k : Fin d) : Circle := ZMod.toCircle (ZMod.finEquiv d k)
-- Averaging the d clock phases kills every off-diagonal entry of the seed.
private lemma orth (i j : Fin d) :
    ∑ k : Fin d, (clockPhases k : ℂ) ^ i.val * star ((clockPhases k : ℂ) ^ j.val) =
    if i = j then (d : ℂ) else 0 := by
  let f (k : ZMod d) := ZMod.stdAddChar (k * ((i.val:ZMod d) - (j.val:ZMod d)))
  have eq (k : Fin d) : (clockPhases k : ℂ) ^ i.val * star ((clockPhases k : ℂ) ^ j.val) =
      f (ZMod.finEquiv d k) := by
    let z := ZMod.finEquiv d k
    change (ZMod.stdAddChar z) ^ i.val * star ((ZMod.toCircle z : ℂ) ^ j.val) = _
    rw [star_pow, RCLike.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
      ← ZMod.stdAddChar_apply,
      ← AddChar.map_neg_eq_inv, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_add_eq_mul]
    congr 1; simp [nsmul_eq_mul]; ring
  simp_rw [eq]; change (∑ k, f ((ZMod.finEquiv d).toEquiv k)) = _
  rw [(ZMod.finEquiv d).toEquiv.sum_comp f]; unfold f
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  have e : ((i.val:ZMod d) - (j.val:ZMod d) = 0) ↔ i = j := by
    rw [sub_eq_zero]; constructor
    · intro h; apply Fin.ext
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using
        congrArg ZMod.val h
    · rintro rfl; rfl
  simp [e]
private lemma twirl (X : H (Fin d)) (hx : Δ X = 1) :
    ∑ k : Fin d, (d : ℝ)⁻¹ • X.conj (clock (clockPhases k)) = 1 := by
  apply HermitianMat.ext; ext i j
  have f (k : Fin d) : (X.conj (clock (clockPhases k))).mat i j =
      X.mat i j * ((clockPhases k : ℂ) ^ i.val * star ((clockPhases k : ℂ) ^ j.val)) := by
    rw [HermitianMat.conj_apply_mat, clock, diagonal_conjTranspose, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    simp only [Pi.star_apply]; ring
  simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul, Matrix.sum_apply,
    Matrix.smul_apply,
    Complex.real_smul, f, ← Finset.mul_sum, orth]; by_cases e : i = j
  · subst j; have h := congrFun₂ (congrArg HermitianMat.mat hx) i i
    rw [delta_mat, Matrix.diagonal_apply_eq] at h
    change X.mat i i = (1 : Matrix (Fin d) (Fin d) ℂ) i i at h
    simp only [ite_true, Matrix.one_apply_eq] at *
    change (((d : ℝ)⁻¹ : ℝ) : ℂ) * (X.mat i i * d) = (1 : Matrix (Fin d) (Fin d) ℂ) i i
    rw [h, Matrix.one_apply_eq, one_mul]; push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast NeZero.ne d)
  · simp [e]
/-- Witness-dependent covariant measurement; the seed need not be a rank-one projector. -/
private def covariant (X : H (Fin d)) (hp : 0 ≤ X) (hd : Δ X = 1) : POVM (Fin d) (Fin d) where
  mats k := (d : ℝ)⁻¹ • X.conj (clock (clockPhases k))
  nonneg k := smul_nonneg (by positivity) (HermitianMat.conj_nonneg _ hp)
  normalized := twirl X hd
omit [NeZero d] in
private lemma rotate_pair (X Y : H (Fin d)) (z : Circle) :
    inner ℝ (X.conj (clock z)) (Y.conj (clock z)) = inner ℝ X Y := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace,
    HermitianMat.conj_apply_mat, HermitianMat.conj_apply_mat]
  let U := clock (d := d) z; have h : Uᴴ * U = 1 := clock_unitary z
  change ((U * X.mat * Uᴴ) * (U * Y.mat * Uᴴ)).trace.re = _
  have e : U * X.mat * Uᴴ * (U * Y.mat * Uᴴ) = U * (X.mat * Y.mat) * Uᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, h, Matrix.one_mul]
  rw [e, trace_mul_cycle, h, Matrix.one_mul]; rfl
private lemma clock_score (ρ : MState (Fin d)) (X : H (Fin d)) (hp : 0 ≤ X) (hd : Δ X = 1) :
    phaseScore ProbDistribution.uniform clockPhases ρ (covariant X hp hd) = inner ℝ ρ.M X / d := by
  have eq (k : Fin d) : inner ℝ ((covariant X hp hd).mats k) (ρ.M.conj (clock (clockPhases k))) =
      (d : ℝ)⁻¹ * inner ℝ ρ.M X := by
    change inner ℝ ((d : ℝ)⁻¹ • X.conj (clock (clockPhases k))) _ = _
    rw [real_inner_smul_left, rotate_pair, real_inner_comm X]
  change (∑ k : Fin d, (ProbDistribution.uniform k : ℝ) * inner ℝ ((covariant X hp hd).mats k)
    (ρ.M.conj (clock (clockPhases k)))) = _
  simp_rw [eq, ProbDistribution.uniform_def]; simp [NeZero.ne d]; field_simp
/-- **Attainable phase-discrimination advantages.** For each finite task divide optimal success
by its largest prior, the optimal success of every incoherent probe. Only nonempty games occur.

Source: Napoli et al., Phys. Rev. Lett. 116 (2016), 150502,
[DOI](https://doi.org/10.1103/PhysRevLett.116.150502), read in
[arXiv:1601.03781v2, (11), p. 4](https://arxiv.org/pdf/1601.03781v2#page=4). -/
@[expose] public def advantages (ρ : MState (Fin d)) : Set ℝ :=
  {r | ∃ (m : ℕ+) (p : ProbDistribution (Fin m)) (z : Fin m → Circle),
    r = bestSuccess p z ρ / Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (p k : ℝ))}

/-- **Operational robustness of coherence.** The least noise weight is attained. One plus this
weight is the greatest ratio of optimal phase-discrimination success to the incoherent benchmark.
For a probe $\rho$ on $d$ basis states the ratio is $1+C_R(\rho)$; the incoherent benchmark
is the largest prior. With $d$ uniformly likely phases $2\pi k/d$, some POVM attains success
$(1+C_R(\rho))/d$.

Source: C. Napoli, T. R. Bromley, M. Cianciaruso, M. Piani, N. Johnston and G. Adesso,
*Robustness of Coherence: An Operational and Observable Measure of Quantum Coherence*,
Phys. Rev. Lett. 116 (2016), 150502, [DOI](https://doi.org/10.1103/PhysRevLett.116.150502),
read in arXiv:1601.03781v2, [(1)–(2), p. 2](https://arxiv.org/pdf/1601.03781v2#page=2),
[(6)–(7), p. 3](https://arxiv.org/pdf/1601.03781v2#page=3) and
[(11), p. 4](https://arxiv.org/pdf/1601.03781v2#page=4). The authors refer to their companion
paper [34] for the detailed proof. -/
public theorem optimal_phase_advantage (ρ : MState (Fin d)) :
    IsLeast (noiseWeights ρ) (robustness ρ) ∧ IsGreatest (advantages ρ) (1 + robustness ρ) ∧
      ∃ M : POVM (Fin d) (Fin d), phaseScore ProbDistribution.uniform clockPhases ρ M =
        bestSuccess ProbDistribution.uniform (clockPhases (d := d)) ρ ∧
      bestSuccess ProbDistribution.uniform (clockPhases (d := d)) ρ = (1 + robustness ρ) / d := by
  obtain ⟨X, D, hX, dx, dd, dom, val, dt, lo⟩ := robust_pair ρ
  have up {m : ℕ} [NeZero m] (p : ProbDistribution (Fin m)) (z : Fin m → Circle) :
      bestSuccess p z ρ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (p k : ℝ)) * D.trace := by
    obtain ⟨M, hM⟩ := (best_attained p z ρ).1; rw [← hM]; exact upper_score p z ρ D dd dom M
  let p : ProbDistribution (Fin d) := ProbDistribution.uniform
  let M := covariant X hX dx
  have bench : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (p k : ℝ)) = (1 : ℝ) / d := by
    simp [p, ProbDistribution.uniform_def]
  have eq : phaseScore p clockPhases ρ M = D.trace / d :=
    (clock_score ρ X hX dx).trans (by rw [val])
  have ub := up p clockPhases; rw [bench] at ub
  have best : bestSuccess p clockPhases ρ = D.trace / d := le_antisymm
    (by simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using ub)
    (eq ▸ (best_attained p clockPhases ρ).2 (Set.mem_range_self M))
  refine ⟨lo, ⟨?_, ?_⟩, M, eq.trans best.symm, dt ▸ best⟩
  · refine ⟨⟨d, NeZero.pos d⟩, p, clockPhases (d := d), ?_⟩
    change 1 + robustness ρ = bestSuccess p (clockPhases (d := d)) ρ /
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (p k : ℝ))
    rw [bench, best, dt]; field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast NeZero.ne d]
  · rintro _ ⟨m, q, z, rfl⟩; let _ : NeZero (m : ℕ) := ⟨m.property.ne'⟩
    apply (div_le_iff₀ (prior_max_pos q)).mpr
    rw [← dt, mul_comm]; exact up q z

end PhyslibExt.QuantumInfo.CoherencePhaseDiscrimination
