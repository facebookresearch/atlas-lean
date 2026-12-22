/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# The minimum-error measurement criterion

## i. Discrimination with prior probabilities

Each measurement outcome guesses the state with that label. Competitors are all finite POVMs
on the same system with the same labels, including measurements with zero effects.

## ii. Proof

An exact rank-one perturbation of a POVM tests the Hermitian part of its score operator in every
unit direction. Positivity of the resulting slack operators and vanishing of their total pairing
with the measurement imply complementary slackness and Hermiticity of the score operator.
-/

noncomputable section
open Matrix
open scoped Matrix ComplexOrder MatrixOrder RealInnerProductSpace

namespace PhyslibExt.QuantumInfo.MinimumError

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

/-- A square matrix on the measured system. -/
private abbrev M (d : Type*) := Matrix d d ℂ
/-- The matrix of each effect, without its positivity certificate. -/
private abbrev eff (E : POVM ι d) (i : ι) : M d := (E.mats i).mat
/-- Prior-weighted state matrices. -/
private abbrev weight (p : ProbDistribution ι) (ρ : ι → MState d) (i : ι) : M d :=
  ((p i : ℝ) : ℂ) • (ρ i).m

/-- **Average success probability.** With prior $p_i$ and state $\rho_i$ under label $i$, the
probability of a correct guess is $\sum_i p_i\operatorname{tr}(\rho_i E_i)$.

Source: S. M. Barnett and S. Croke, *On the conditions for discrimination between quantum states
with minimum error*, read in arXiv:0810.1919v1,
[Eq. (5), p. 2](https://arxiv.org/pdf/0810.1919v1#page=2). -/
@[expose] public def success (p : ProbDistribution ι) (ρ : ι → MState d) (E : POVM ι d) : ℝ :=
  ∑ i, (p i : ℝ) * ((E.measure (ρ i) i) : ℝ)

/-- **Score operator.** The candidate measurement determines $\Gamma=\sum_i p_i\rho_i E_i$,
with the effect on the right. Hermiticity is not assumed.

Source: S. M. Barnett and S. Croke, *On the conditions for discrimination between quantum states
with minimum error*, read in arXiv:0810.1919v1,
[Eq. (8), p. 2](https://arxiv.org/pdf/0810.1919v1#page=2). -/
@[expose] public def scoreOperator (p : ProbDistribution ι) (ρ : ι → MState d) (E : POVM ι d) :
    Matrix d d ℂ := ∑ i, (((p i : ℝ) : ℂ) • (ρ i).m) * (E.mats i).mat

omit [DecidableEq ι] in
private lemma herm_weight (p : ProbDistribution ι) (ρ : ι → MState d) (i) :
    (weight p ρ i).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul]; change _ • (ρ i).mᴴ = _
  rw [show (ρ i).mᴴ = (ρ i).m from (ρ i).M.H]; simp [weight]

omit [DecidableEq ι] in
private lemma trace_score (p : ProbDistribution ι) (ρ : ι → MState d) (E : POVM ι d) :
    (scoreOperator p ρ E).trace.re = success p ρ E := by
  rw [scoreOperator, trace_sum, Complex.re_sum, success]
  apply Finset.sum_congr rfl; intro i _
  change (((((p i : ℝ) : ℂ) • (ρ i).m) * eff E i).trace).re = _
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change (p i : ℝ) * _ = _ * inner ℝ (E.mats i) (ρ i).M
  rw [HermitianMat.inner_eq_re_trace, trace_mul_comm]; rfl

omit [DecidableEq ι] in
private lemma sum_eff (E : POVM ι d) : ∑ i, eff E i = 1 := by
  simpa only [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using
    congrArg HermitianMat.mat E.normalized

omit [DecidableEq d] in
private lemma pos_pair {A B : M d} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace ∧ ((A * B).trace.re = 0 → A * B = 0) := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change A = Xᴴ * X at hX; change B = Yᴴ * Y at hY
  let C := X * Yᴴ
  have tr : (A * B).trace = (C * Cᴴ).trace := by
    rw [hX, hY]; change _ = (X * Yᴴ * (X * Yᴴ)ᴴ).trace
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = (Xᴴ * ((X * Yᴴ) * Y)).trace := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [tr]; have pos := (posSemidef_self_mul_conjTranspose C).trace_nonneg
  refine ⟨pos, fun e ↦ ?_⟩
  have ce := trace_mul_conjTranspose_self_eq_zero_iff.mp
    (Complex.ext e (Complex.nonneg_iff.mp pos).2.symm)
  calc A * B = Xᴴ * C * Y := by rw [hX, hY]; dsimp [C]; simp only [Matrix.mul_assoc]
       _ = 0 := by rw [ce, Matrix.mul_zero, Matrix.zero_mul]

/-- Compression of the old effects and transfer of the freed effect to label $j$. -/
private def move (E : POVM ι d) (j : ι) (P : M d) (hP : P.PosSemidef) (id : P * P = P)
    (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) : POVM ι d := by
  let T : M d := 1 - (t : ℂ) • P
  let c : ℂ := 2 * (t : ℂ) - (t : ℂ) ^ 2
  have hp : 0 ≤ c := by dsimp [c]; exact_mod_cast (show 0 ≤ 2 * t - t ^ 2 by nlinarith)
  let F (i : ι) := T * eff E i * Tᴴ + if j = i then c • P else 0
  have pos (i) : (F i).PosSemidef := by
    apply PosSemidef.add
    · exact (HermitianMat.zero_le_iff.mp (E.nonneg i)).mul_mul_conjTranspose_same T
    · split_ifs
      · exact hP.smul hp
      · exact .zero
  refine ⟨fun i ↦ ⟨F i, (pos i).1⟩, fun i ↦ HermitianMat.zero_le_iff.mpr (pos i), ?_⟩
  apply HermitianMat.ext
  refine (HermitianMat.mat_finset_sum (fun i ↦ ⟨F i, (pos i).1⟩) Finset.univ).trans ?_
  change ∑ i, F i = 1
  have hT : Tᴴ = T := by simp [T, conjTranspose_sub, conjTranspose_smul, hP.1.eq]
  change (∑ i, (T * eff E i * Tᴴ + if j = i then c • P else 0)) = 1
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_eff, Matrix.mul_one,
    Fintype.sum_ite_eq, hT]; dsimp only [T, c]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, id]; module

private lemma move_eff (E : POVM ι d) (j : ι) (P : M d) (hP : P.PosSemidef) (id : P * P = P)
    (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) (i : ι) :
    eff (move E j P hP id t ht h1) i =
      (1 - (t : ℂ) • P) * eff E i * (1 - (t : ℂ) • P) +
        if j = i then (2 * (t : ℂ) - (t : ℂ) ^ 2) • P else 0 := by
  have e : (1 - (t : ℂ) • P)ᴴ = 1 - (t : ℂ) • P := by
    simp [conjTranspose_sub, conjTranspose_smul, hP.1.eq]
  exact congrArg (fun T : M d ↦ (1 - (t : ℂ) • P) * eff E i * T +
    if j = i then (2 * (t : ℂ) - (t : ℂ) ^ 2) • P else 0) e

private lemma expansion (H F P : M d) (t : ℂ) :
    H * ((1 - t • P) * F * (1 - t • P)) =
      H * F - t • (H * F * P + H * P * F) + t ^ 2 • (H * P * F * P) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, smul_add]; module

private lemma gain (p : ProbDistribution ι) (ρ : ι → MState d) (E : POVM ι d)
    (P : M d) (hP : P.PosSemidef) (id : P * P = P) (j : ι) (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    let G := scoreOperator p ρ E
    let b := ((∑ i, weight p ρ i * P * eff E i * P).trace - (weight p ρ j * P).trace).re
    success p ρ (move E j P hP id t ht h1) - success p ρ E =
      t * (2 * (weight p ρ j * P).trace.re - ((G + Gᴴ) * P).trace.re) + t ^ 2 * b := by
  let H := weight p ρ; let F := eff E; let G := scoreOperator p ρ E
  have adj : Gᴴ = ∑ i, F i * H i := by
    change (∑ i, H i * F i)ᴴ = _; rw [conjTranspose_sum]; apply Finset.sum_congr rfl
    intro i _; rw [conjTranspose_mul, show (F i)ᴴ = F i from (E.mats i).H,
      show (H i)ᴴ = H i from herm_weight p ρ i]
  have cyc (i) : (H i * P * F i).trace = (F i * H i * P).trace := trace_mul_cycle ..
  have first : ∑ i, (H i * F i * P + H i * P * F i).trace = ((G + Gᴴ) * P).trace := by
    simp only [trace_add, cyc, Finset.sum_add_distrib, adj, Matrix.add_mul, ← trace_sum,
      ← Finset.sum_mul]; rfl
  let A := ∑ i, H i * P * F i * P
  let c := 2 * (t : ℂ) - (t : ℂ) ^ 2
  have transfer : (∑ i, H i * (if j = i then c • P else 0)) = c • (H j * P) := by
    simp [mul_ite]
  have tr : (scoreOperator p ρ (move E j P hP id t ht h1)).trace = G.trace -
      (t : ℂ) * ((G + Gᴴ) * P).trace + (t : ℂ) ^ 2 * A.trace + c * (H j * P).trace := by
    change (∑ i, H i * eff (move E j P hP id t ht h1) i).trace = _
    simp_rw [move_eff, Matrix.mul_add, expansion]; rw [Finset.sum_add_distrib, transfer, trace_add]
    rw [← first]
    change _ = (∑ i, H i * F i).trace - _ + (t : ℂ) ^ 2 * (∑ i, H i * P * F i * P).trace + _
    simp only [trace_sum, trace_add, trace_sub, trace_smul, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, F]
  rw [← trace_score, ← trace_score, tr]; dsimp only [c, G, A, H, F]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.mul_im, ← Complex.ofReal_pow,
    mul_zero, zero_mul, sub_zero]; norm_num; ring

-- A positive linear coefficient gives a strict finite improvement, whatever the remainder is.
private lemma improving_step {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 < 2 * t * a + t ^ 2 * b := by
  let t := min 1 (a / (1+|b|))
  have den : 0 < 1+|b| := by positivity
  have ht : 0 < t := lt_min zero_lt_one (div_pos ha den)
  have bound : t * (1+|b|) ≤ a := (le_div_iff₀ den).mp (min_le_right ..)
  refine ⟨t, ht.le, min_le_left .., ?_⟩
  have hb := mul_le_mul_of_nonneg_left (neg_abs_le b) ht.le
  have pos : 0 < 2 * a + t * b := by nlinarith
  nlinarith [mul_pos ht pos]

private lemma test_all_pure {X : M d} (hx : X.IsHermitian)
    (h : ∀ u : Ket d, 0 ≤ (X * (MState.pure u).m).trace.re) : X.PosSemidef := by
  apply hx.posSemidef_iff_eigenvalues_nonneg.mpr; intro i
  let v := hx.eigenvectorBasis i
  let u : Ket d := ⟨v.ofLp, by
    change ∑ a, ‖v a‖^2 = 1
    rw [← EuclideanSpace.norm_sq_eq, hx.eigenvectorBasis.orthonormal.1 i]; norm_num⟩
  have eq : (X * (MState.pure u).m).trace = star v.ofLp ⬝ᵥ (X *ᵥ v.ofLp) := by
    change (X * vecMulVec v.ofLp (star v.ofLp)).trace = _
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  change 0 ≤ hx.eigenvalues i; rw [hx.eigenvalues_eq]
  change 0 ≤ (star v.ofLp ⬝ᵥ (X *ᵥ v.ofLp)).re; rw [← eq]; exact h u

omit [DecidableEq ι] in
private lemma necessary (p : ProbDistribution ι) (ρ : ι → MState d) (E : POVM ι d)
    (opt : ∀ F : POVM ι d, success p ρ F ≤ success p ρ E) :
    (scoreOperator p ρ E).IsHermitian ∧ ∀ j, (scoreOperator p ρ E - weight p ρ j).PosSemidef := by
  classical
  let G := scoreOperator p ρ E
  let S := (1 / 2 : ℂ) • (G + Gᴴ)
  have sh : S.IsHermitian := by
    change ((1 / 2 : ℂ) • (G + Gᴴ))ᴴ = _
    simp [conjTranspose_smul, conjTranspose_add, S, add_comm]
  have dom (j) : (S - weight p ρ j).PosSemidef := by
    apply test_all_pure (sh.sub (herm_weight p ρ j)); intro u
    let P := (MState.pure u).m
    have pp : P.PosSemidef := (MState.pure u).psd
    have id : P * P = P := MState.pure_mul_self u
    let H := weight p ρ j
    let a := (H * P).trace.re - (S * P).trace.re
    have aeq : 2 * a = 2 * (H * P).trace.re - ((G + Gᴴ) * P).trace.re := by
      simp only [a, S, Matrix.smul_mul, trace_smul, smul_eq_mul]; norm_num [Complex.mul_re]; ring
    have le : a ≤ 0 := by
      by_contra! neg
      let b := ((∑ i, weight p ρ i * P * eff E i * P).trace - (H * P).trace).re
      obtain ⟨t, ht, h1, imp⟩ := improving_step neg b
      have ge := gain p ρ E P pp id j t ht h1
      change success p ρ (move E j P pp id t ht h1) - success p ρ E =
        t * (2 * (H * P).trace.re - ((G + Gᴴ) * P).trace.re) + t ^ 2 * b at ge
      rw [← aeq] at ge
      linarith [opt (move E j P pp id t ht h1), show 2 * t * a = t * (2 * a) by ring]
    change 0 ≤ ((S - H) * P).trace.re
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re]; exact sub_nonneg.mpr (sub_nonpos.mp le)
  have total : ∑ i, ((S - weight p ρ i) * eff E i).trace.re = 0 := by
    simp only [Matrix.sub_mul, trace_sub, Complex.sub_re, Finset.sum_sub_distrib,
      ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, sum_eff, Matrix.mul_one]
    change S.trace.re - G.trace.re = 0
    simp only [S, trace_smul, trace_add, trace_conjTranspose, smul_eq_mul]
    norm_num [Complex.mul_re]; ring
  have pairs (i) := pos_pair (dom i) (HermitianMat.zero_le_iff.mp (E.nonneg i))
  have term (i) := (Complex.nonneg_iff.mp (pairs i).1).1
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ term i)).mp total
  have eq : S = G := by
    calc S = ∑ i, S * eff E i := by rw [← Finset.mul_sum, sum_eff, Matrix.mul_one]
         _ = ∑ i, weight p ρ i * eff E i := by
               apply Finset.sum_congr rfl; intro i _; apply sub_eq_zero.mp
               rw [← Matrix.sub_mul]; exact (pairs i).2 (each i (Finset.mem_univ _))
         _ = G := rfl
  change G.IsHermitian ∧ ∀ j, (G - weight p ρ j).PosSemidef
  rw [← eq]; exact ⟨sh, dom⟩

omit [DecidableEq ι] in
/-- **Holevo–Yuen–Kennedy–Lax optimality criterion.** For a finite ensemble of density matrices
$\rho_i$ with priors $p_i$, a POVM with effects $E_i$ maximizes average success among all POVMs
with the same outcome labels if and only if $\Gamma=\sum_i p_i\rho_i E_i$ is Hermitian and
$\Gamma-p_j\rho_j$ is positive semidefinite for every $j$. Priors and effects may be zero.

Source: S. M. Barnett and S. Croke, *On the conditions for discrimination between quantum states
with minimum error*, read in [arXiv:0810.1919v1](https://arxiv.org/pdf/0810.1919v1#page=2).
Barnett and Croke give the score and domination condition in (7)–(8), p. 2, and prove necessity in
(10)–(16), pp. 2–3. Their introduction, p. 1, attributes the established conditions to [3]–[6]
(not read). -/
public theorem optimal_iff (p : ProbDistribution ι) (ρ : ι → MState d) (E : POVM ι d) :
    (∀ F : POVM ι d, success p ρ F ≤ success p ρ E) ↔ (scoreOperator p ρ E).IsHermitian ∧
      ∀ j, (scoreOperator p ρ E - (((p j : ℝ) : ℂ) • (ρ j).m)).PosSemidef := by
  constructor
  · exact necessary p ρ E
  · rintro ⟨_, hd⟩ F
    let G := scoreOperator p ρ E
    have pos (j) := (Complex.nonneg_iff.mp (pos_pair (hd j)
      (HermitianMat.zero_le_iff.mp (F.nonneg j))).1).1
    rw [← trace_score, ← trace_score]
    change (∑ i, weight p ρ i * eff F i).trace.re ≤ G.trace.re
    rw [trace_sum, Complex.re_sum]
    calc _ ≤ ∑ i, (G * eff F i).trace.re := by
               apply Finset.sum_le_sum; intro i _
               apply sub_nonneg.mp
               simpa only [Matrix.sub_mul, trace_sub, Complex.sub_re] using pos i
         _ = _ := by rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, sum_eff, Matrix.mul_one]

end PhyslibExt.QuantumInfo.MinimumError
