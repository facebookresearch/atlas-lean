/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/LinearAlgebra/RandomBernoulliMatrices.lean` (leanprover/lean-eval, revision
38361be884302c7edce1908c4aef8296eb2cb27e, problem `annals_random_bernoulli_matrices`, manifest
`manifests/problems/annals_random_bernoulli_matrices.toml`, rev 1, submitter David Ledvinka),
based on `AnnalsChallenge/AnnalsOfMathematics/2020-191-2-RandomBernoulliMatrices.lean`
(https://github.com/ImperialCollegeLondon/AnnalsChallenge, v1.0.0, e32eb14).
Copyright (c) 2025 David Ledvinka. All rights reserved.
Copyright 2026 Lean FRO, LLC.
Authors: David Ledvinka (AnnalsChallenge file and lean-eval problem submission).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The adapted portions are the statements and docstrings of `σ_min`, `rademacherMeasure`,
`theorem_A`, `corollary_1` and `corollary_2`. Changes made: the statements are proved. ATLAS moved
these declarations here from `WantedExt/Probability/RandomBernoulliMatricesWanted.lean` with the
same names and statements.

Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied. See the License for the specific language governing permissions
and limitations under the License. lean-eval ships no `NOTICE` file.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.TheoremA
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal

/-!
# Singularity of random Bernoulli matrices

K. Tikhomirov, `Singularity of random Bernoulli matrices`, Annals of Math, 191 (2) 2020:
Theorem A and its two corollaries. Theorem A follows from its finite-model form
`theoremA_finite` through `measureReal_matrix_eq_bernProb`; the corollaries follow from
Theorem A and the lower bounds from a zero column and from two equal rows.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatricesWanted

set_option autoImplicit false

namespace RandomBernoulliMatrices

open Matrix MeasureTheory ProbabilityTheory Measure Filter unitInterval

open scoped ENNReal

/-- **Smallest singular value of a matrix.** Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, and
let $M$ be a matrix over $\mathbb{K}$ whose rows and columns are indexed by finite sets $n$ and $m$.
Its smallest singular value is the real number
$\sigma_{\min}(M) = \inf_{x \in \mathbb{K}^m,\ \lVert x \rVert_2 = 1} \lVert Mx \rVert_2$, where
$\lVert \cdot \rVert_2$ is the Euclidean norm. When $m$ is empty there are no unit vectors, and
$\sigma_{\min}(M) = 0$. -/
noncomputable def σ_min {𝕜 n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [RCLike 𝕜] (M : Matrix n m 𝕜) :=
  ⨅ x : {x : EuclideanSpace 𝕜 m // ‖x‖ = 1}, ‖M.toEuclideanLin x‖

/-- **Rademacher measure on the real line.** The Rademacher measure is the probability measure on
$\mathbb{R}$ that assigns mass $1/2$ to $1$ and mass $1/2$ to $-1$. -/
noncomputable def rademacherMeasure : Measure ℝ :=
  bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num⟩


section Helpers

/-- For `0 < n`, if `σ_min M ≤ r < r'`, then some unit vector `x` has `‖M x‖ ≤ r'`. -/
private theorem exists_unit_of_σ_min_le {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    {r r' : ℝ} (h : σ_min M ≤ r) (hr : r < r') :
    MathlibExt.Probability.RandomBernoulliMatrices.HasSmallImage M
      (MathlibExt.Probability.RandomBernoulliMatrices.unitSphere n) r' := by
  have : Nonempty {x : EuclideanSpace ℝ (Fin n) // ‖x‖ = 1} :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩⟩
  obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt h hr)
  exact ⟨x.1, x.2, hx.le⟩

/-- A singular square matrix `M` has `σ_min M ≤ r` for every `r ≥ 0`. -/
private theorem σ_min_le_of_det_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.det = 0)
    {r : ℝ} (hr : 0 ≤ r) : σ_min M ≤ r := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v with hw
  have hw0 : w ≠ 0 := fun h0 => hv0 (by simpa [hw] using congrArg WithLp.ofLp h0)
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hMw : M.toEuclideanLin w = 0 := by
    apply (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective
    simp [hw, hv]
  have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  calc σ_min M ≤ ‖M.toEuclideanLin (‖w‖⁻¹ • w)‖ :=
        ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨_, hunit⟩ :
          {x : EuclideanSpace ℝ (Fin n) // ‖x‖ = 1})
    _ = 0 := by rw [map_smul, hMw, smul_zero, norm_zero]
    _ ≤ r := hr

/-- If `0 < a`, `q n ≥ 0` for all `n`, `a ^ n ≤ q n` eventually, and for every `ε > 0`
eventually `q n ≤ (a + ε) ^ n`, then `q n = (a + o n) ^ n` for all `n > 0` with `o = o(1)`. -/
private theorem exists_isLittleO_of_bounds {q : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hq : ∀ n, 0 ≤ q n)
    (hlow : ∀ᶠ n in atTop, a ^ n ≤ q n) (hup : ∀ ε > 0, ∀ᶠ n in atTop, q n ≤ (a + ε) ^ n) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ n > 0, q n = (a + o n) ^ n := by
  refine ⟨fun n => q n ^ ((n : ℝ)⁻¹) - a, ?_, fun n hn => ?_⟩
  · refine Asymptotics.isLittleO_one_iff ℝ |>.mpr ?_
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · filter_upwards [hlow, eventually_gt_atTop 0] with n hn hn0
      have hn0' : n ≠ 0 := hn0.ne'
      have : a ≤ q n ^ ((n : ℝ)⁻¹) := by
        calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha.le hn0').symm
          _ ≤ q n ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hn (by positivity)
      linarith
    · filter_upwards [hup (b / 2) (by linarith), eventually_gt_atTop 0] with n hn hn0
      have hn0' : n ≠ 0 := hn0.ne'
      have : q n ^ ((n : ℝ)⁻¹) ≤ a + b / 2 := by
        calc q n ^ ((n : ℝ)⁻¹) ≤ ((a + b / 2) ^ n) ^ ((n : ℝ)⁻¹) :=
              Real.rpow_le_rpow (hq n) hn (by positivity)
          _ = a + b / 2 := Real.pow_rpow_inv_natCast (by linarith) hn0'
      linarith
  · simp only [add_sub_cancel]
    exact (Real.rpow_inv_natCast_pow (hq n) hn.ne').symm

open MathlibExt.Probability.RandomBernoulliMatrices in
/-- Lower bound of Corollary 1: for `0 < n` and a random `n × n` matrix with independent
Bernoulli(`p`) entries, `P(det B = 0) ≥ (1 - p)^n`, the probability that the first column
vanishes. -/
private theorem pow_le_measureReal_det_eq_zero {p : I} {n : ℕ} (hn : 0 < n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hindep : iIndepFun (fun x : Fin n × Fin n ↦ (B · x.1 x.2)) P)
    (hlaw : ∀ i j, HasLaw (B · i j) (bernoulliMeasure 1 0 p) P) :
    (1 - (p : ℝ)) ^ n ≤ P.real {ω | (B ω).det = 0} := by
  have hq : IsCoinVec (fun _ : Fin n × Fin n => (p : ℝ)) := isCoinVec_const p.2.1 p.2.2
  have htr := measureReal_matrix_eq_bernProb hindep hlaw {A | A.det = 0}
  let e : Fin n ↪ Fin n × Fin n := ⟨fun i => (i, ⟨0, hn⟩), fun a b h => (Prod.ext_iff.1 h).1⟩
  have hcol := wProb_comp_embedding (fun _ : Fin n × Fin n => (p : ℝ)) e
    {u : Fin n → Bool | ∀ i, u i = false}
  have hval : wProb (fun _ : Fin n => (p : ℝ)) {u | ∀ i, u i = false} = (1 - p) ^ n := by
    unfold wProb
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [Set.indicator, wWeight]
    · intro v _ hv
      have : v ∉ {u : Fin n → Bool | ∀ i, u i = false} := fun h => hv (funext h)
      simp [Set.indicator_of_notMem this]
    · simp
  calc (1 - (p : ℝ)) ^ n = wProb (fun _ : Fin n => (p : ℝ)) {u | ∀ i, u i = false} := hval.symm
    _ = bernProb (p : ℝ) {v : Fin n × Fin n → Bool | v ∘ e ∈ {u | ∀ i, u i = false}} :=
        hcol.symm
    _ ≤ bernProb (p : ℝ) {b | boolMat b ∈ {A : Matrix (Fin n) (Fin n) ℝ | A.det = 0}} := by
        refine wProb_mono hq fun b hb => ?_
        refine Matrix.det_eq_zero_of_column_eq_zero ⟨0, hn⟩ fun i => ?_
        have : b (i, ⟨0, hn⟩) = false := hb i
        simp [boolMat, this]
    _ = P.real {ω | (B ω).det = 0} := htr.symm

open MathlibExt.Probability.RandomBernoulliMatrices in
/-- Lower bound of Corollary 2: for `2 ≤ n` and a random `n × n` matrix with independent
Rademacher entries, `P(det M = 0) ≥ (1/2)^n`, the probability that the first two rows agree. -/
private theorem half_pow_le_measureReal_det_eq_zero {n : ℕ} (hn : 2 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hindep : iIndepFun (fun x : Fin n × Fin n ↦ (M · x.1 x.2)) P)
    (hlaw : ∀ i j, HasLaw (M · i j) rademacherMeasure P) :
    (1 / 2 : ℝ) ^ n ≤ P.real {ω | (M ω).det = 0} := by
  have hn0 : 0 < n := by omega
  have hq : IsCoinVec (fun _ : Fin n × Fin n => (1 / 2 : ℝ)) :=
    isCoinVec_const (by norm_num) (by norm_num)
  have htr := measureReal_eq_bernProb (X := fun x : Fin n × Fin n => (M · x.1 x.2))
    (x := 1) (y := -1) (by norm_num) (p := ⟨1 / 2, by norm_num⟩) hindep
    (fun x => hlaw x.1 x.2) {f | (Matrix.of fun i j => f (i, j)).det = 0}
  let r₀ : Fin n := ⟨0, hn0⟩
  let r₁ : Fin n := ⟨1, by omega⟩
  let e : Fin n × Fin 2 ↪ Fin n × Fin n :=
    ⟨fun x => (⟨x.2.1, lt_of_lt_of_le x.2.2 hn⟩, x.1), fun a b h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext h.2 (Fin.ext h.1)⟩
  let T : Set (Fin 2 → Bool) := {w | w 0 = w 1}
  have hcol := wProb_comp_embedding (fun _ : Fin n × Fin n => (1 / 2 : ℝ)) e
    {u : Fin n × Fin 2 → Bool | ∀ j, (fun b => u (j, b)) ∈ T}
  have hrows := bernProb_rows (1 / 2 : ℝ) (fun _ : Fin n => T)
  have hT : bernProb (1 / 2 : ℝ) T = 1 / 2 := by
    change wProb (fun _ : Fin 2 => (1 / 2 : ℝ)) T = 1 / 2
    unfold wProb
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [T, Set.indicator, wWeight, Fin.prod_univ_two]
    norm_num
  calc (1 / 2 : ℝ) ^ n = ∏ _j : Fin n, bernProb (1 / 2 : ℝ) T := by
        rw [hT, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = bernProb (1 / 2 : ℝ) {v : Fin n × Fin n → Bool | v ∘ e ∈
          {u : Fin n × Fin 2 → Bool | ∀ j, (fun b => u (j, b)) ∈ T}} := by
        exact (hcol.trans hrows).symm
    _ ≤ bernProb (1 / 2 : ℝ) {v : Fin n × Fin n → Bool | (fun x => if v x then (1 : ℝ) else -1) ∈
          {f : Fin n × Fin n → ℝ | (Matrix.of fun i j => f (i, j)).det = 0}} := by
        refine wProb_mono hq fun v hv => ?_
        refine Matrix.det_zero_of_row_eq (i := r₀) (j := r₁) (by simp [r₀, r₁, Fin.ext_iff]) ?_
        funext j
        have h1 : v (r₀, j) = v (r₁, j) := hv j
        simp [h1]
    _ = P.real {ω | (M ω).det = 0} := htr.symm

/-- The upper bound shared by both corollaries: if `C > 0` and
`P(σ_min (B + s J) ≤ t / √n) ≤ (1 - p + ε)^n + C t` for every `t > 0`, then
`P(det (B + s J) = 0) ≤ (1 - p + ε)^n`. -/
private theorem measureReal_det_eq_zero_le {p : I} {n : ℕ} (hn : 0 < n) {ε C s : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ t : ℝ, 0 < t →
      P.real {ω : Ω | σ_min (B ω + of (fun _ _ ↦ s)) ≤ t / √n} ≤ (1 - p + ε) ^ n + C * t)
    (hC : 0 < C) :
    P.real {ω | (B ω + of (fun _ _ ↦ s)).det = 0} ≤ (1 - p + ε) ^ n := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hsqrt : 0 ≤ (η / C) / √n := by positivity
  calc P.real {ω | (B ω + of (fun _ _ ↦ s)).det = (0 : ℝ)}
      ≤ P.real {ω : Ω | σ_min (B ω + of (fun _ _ ↦ s)) ≤ (η / C) / √n} :=
        measureReal_mono fun ω hω => σ_min_le_of_det_eq_zero _ hω hsqrt
    _ ≤ (1 - p + ε) ^ n + C * (η / C) := hA _ (by positivity)
    _ = (1 - p + ε) ^ n + η := by field_simp

end Helpers

/--
**Tikhomirov's Theorem A: smallest singular value of shifted Bernoulli matrices.** Let
$0 < p \le 1/2$ and $\varepsilon > 0$, and write $\sigma_{\min}(A)$ for the smallest singular value
of a real square matrix $A$. There exist a natural number $N > 0$ and a real number $C > 0$ such
that for every $n \ge N$ the following holds. Let $B$ be a random $n \times n$ real matrix on a
probability space $(\Omega, P)$ whose $n^2$ entries are mutually independent and each equal to $1$
with probability $p$ and to $0$ with probability $1 - p$, and let $J$ be the $n \times n$ matrix
all of whose entries are $1$. Then for every $s \in [-1, 0]$ and every real $t > 0$,
$$P\bigl(\sigma_{\min}(B + sJ) \le t / \sqrt{n}\bigr) \le (1 - p + \varepsilon)^n + C t.$$

Source: K. Tikhomirov, `Singularity of random Bernoulli matrices`, Annals of Math, 191 (2) 2020.
Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2020-191-2-RandomBernoulliMatrices.lean
Via leanprover/lean-eval@38361be, problem `annals_random_bernoulli_matrices`.
-/
theorem theorem_A {p : I} {ε : ℝ} (hp₀ : 0 < p) (hp₁ : (p : ℝ) ≤ 1 / 2) (hε : 0 < ε) :
    ∃ N > 0, ∃ C > 0, ∀ n ≥ N,
      ∀ (Ω : Type*) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (B : Ω → Matrix (Fin n) (Fin n) ℝ)
        (_B_indep : iIndepFun (fun x : Fin n × Fin n ↦ (B · x.1 x.2)) P)
        (_B_bernoulli : ∀ i j, HasLaw (B · i j) (bernoulliMeasure 1 0 p) P),
        ∀ s : ℝ, -1 ≤ s ∧ s ≤ 0 → ∀ t : ℝ, 0 < t →
          P.real {ω : Ω | σ_min (B ω + of (fun _ _ ↦ s)) ≤ t / √n} ≤ (1 - p + ε) ^ n + C * t := by
  have hp0 : (0 : ℝ) < p := hp₀
  obtain ⟨N, hN, C, hC, h⟩ :=
    MathlibExt.Probability.RandomBernoulliMatrices.theoremA_finite hp0 hp₁ hε
  refine ⟨N, hN, 2 * C, by positivity, fun n hn Ω _ P B hind hlaw s hs t ht => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le hN hn
  have htr := MathlibExt.Probability.RandomBernoulliMatrices.measureReal_matrix_eq_bernProb
    hind hlaw {M | σ_min (M + of (fun _ _ ↦ s)) ≤ t / √n}
  simp only [Set.mem_ofPred_eq] at htr
  rw [htr]
  have hq : MathlibExt.Probability.RandomBernoulliMatrices.IsCoinVec
      (fun _ : Fin n × Fin n => (p : ℝ)) :=
    MathlibExt.Probability.RandomBernoulliMatrices.isCoinVec_const hp0.le
      (by linarith)
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  calc MathlibExt.Probability.RandomBernoulliMatrices.bernProb (p : ℝ)
        {b : Fin n × Fin n → Bool |
          σ_min (MathlibExt.Probability.RandomBernoulliMatrices.boolMat b +
            of (fun _ _ ↦ s)) ≤ t / √n}
      ≤ MathlibExt.Probability.RandomBernoulliMatrices.bernProb (p : ℝ)
          {b : Fin n × Fin n → Bool |
            MathlibExt.Probability.RandomBernoulliMatrices.HasSmallImage
              (MathlibExt.Probability.RandomBernoulliMatrices.shiftedMat s b)
              (MathlibExt.Probability.RandomBernoulliMatrices.unitSphere n) (2 * t / √n)} := by
        refine MathlibExt.Probability.RandomBernoulliMatrices.wProb_mono hq fun b hb => ?_
        refine exists_unit_of_σ_min_le hn0 _ hb ?_
        gcongr
        linarith
    _ ≤ (1 - p + ε) ^ n + C * (2 * t) := h n hn s hs.1 hs.2 (2 * t) (by positivity)
    _ = (1 - p + ε) ^ n + 2 * C * t := by ring

/--
**Singularity probability of Bernoulli matrices.** Let $0 < p \le 1/2$. For each $n$, let $B_n$ be
a random $n \times n$ real matrix on a probability space $(\Omega_n, P_n)$ whose $n^2$ entries are
mutually independent and each equal to $1$ with probability $p$ and to $0$ with probability $1 - p$.
Then there is a function $o : \mathbb{N} \to \mathbb{R}$ with $o(n) \to 0$ as $n \to \infty$ such
that $P_n(\det B_n = 0) = (1 - p + o(n))^n$ for every $n \ge 1$.

Source: K. Tikhomirov, `Singularity of random Bernoulli matrices`, Annals of Math, 191 (2) 2020.
Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2020-191-2-RandomBernoulliMatrices.lean
Via leanprover/lean-eval@38361be, problem `annals_random_bernoulli_matrices`.
-/
theorem corollary_1 {p : I} (hp₀ : 0 < p) (hp₁ : (p : ℝ) ≤ 1 / 2)
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {B : (n : ℕ) → Ω n → Matrix (Fin n) (Fin n) ℝ}
    (B_indep : ∀ n, iIndepFun (fun x : Fin n × Fin n ↦ (B n · x.1 x.2)) (P n))
    (B_bernoulli : ∀ n i j, HasLaw (B n · i j) (bernoulliMeasure 1 0 p) (P n)) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ n > 0, (P n).real {ω | (B n ω).det = 0} = (1 - p + o n) ^ n := by
  have hp0 : (0 : ℝ) < p := hp₀
  have ha : (0 : ℝ) < 1 - p := by linarith
  refine exists_isLittleO_of_bounds ha (fun n => measureReal_nonneg) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact pow_le_measureReal_det_eq_zero hn (B_indep n) (B_bernoulli n)
  · intro ε hε
    obtain ⟨N, hN, C, hC, hA⟩ := theorem_A hp₀ hp₁ hε
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn0 : 0 < n := lt_of_lt_of_le hN hn
    have : IsProbabilityMeasure (P n) := (B_bernoulli n ⟨0, hn0⟩ ⟨0, hn0⟩).isProbabilityMeasure
    have h := measureReal_det_eq_zero_le hn0 (s := 0)
      (fun t ht => hA n hn (Ω n) (mΩ n) (P n) (B n) (B_indep n) (B_bernoulli n) 0
        ⟨by norm_num, le_rfl⟩ t ht) hC
    have h0 : ∀ ω, B n ω + of (fun _ _ ↦ (0 : ℝ)) = B n ω := fun ω => by
      ext i j
      simp
    simpa only [h0, add_sub_cancel] using h

/--
**Singularity probability of Rademacher matrices.** For each $n$, let $M_n$ be a random
$n \times n$ real matrix on a probability space $(\Omega_n, P_n)$ whose $n^2$ entries are mutually
independent and each have the Rademacher law, with mass $1/2$ at each of $1$ and $-1$. Then there
is a function $o : \mathbb{N} \to \mathbb{R}$ with $o(n) \to 0$ as $n \to \infty$ such that
$P_n(\det M_n = 0) = (1/2 + o(n))^n$ for every $n \ge 1$.

Source: K. Tikhomirov, `Singularity of random Bernoulli matrices`, Annals of Math, 191 (2) 2020.
Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2020-191-2-RandomBernoulliMatrices.lean
Via leanprover/lean-eval@38361be, problem `annals_random_bernoulli_matrices`.
-/
theorem corollary_2 {Ω : ℕ → Type*} (mΩ : ∀ n, MeasurableSpace (Ω n)) {P : (n : ℕ) → Measure (Ω n)}
    {M : (n : ℕ) → Ω n → Matrix (Fin n) (Fin n) ℝ}
    (M_indep : ∀ n, iIndepFun (fun x : Fin n × Fin n ↦ (M n · x.1 x.2)) (P n))
    (M_rademacher : ∀ n i j, HasLaw (M n · i j) rademacherMeasure (P n)) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ n > 0, (P n).real {ω | (M n ω).det = 0} = (1 / 2 + o n) ^ n := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  set q : I := ⟨1 / 2, by norm_num⟩ with hqdef
  have hq0 : 0 < q := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have hq1 : (q : ℝ) ≤ 1 / 2 := le_rfl
  refine exists_isLittleO_of_bounds hhalf (fun n => measureReal_nonneg) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact half_pow_le_measureReal_det_eq_zero hn (M_indep n) (M_rademacher n)
  · intro ε hε
    obtain ⟨N, hN, C, hC, hA⟩ := theorem_A hq0 hq1 hε
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn0 : 0 < n := lt_of_lt_of_le hN hn
    -- The Bernoulli(1/2) matrix `B = M / 2 + J / 2`.
    set B : Ω n → Matrix (Fin n) (Fin n) ℝ := fun ω => of fun i j => 1 / 2 * M n ω i j + 1 / 2
      with hB
    have hBind : iIndepFun (fun x : Fin n × Fin n ↦ (B · x.1 x.2)) (P n) :=
      (M_indep n).comp (fun _ y => 1 / 2 * y + 1 / 2) (fun _ => by fun_prop)
    have hBlaw : ∀ i j, HasLaw (B · i j) (bernoulliMeasure 1 0 q) (P n) := by
      intro i j
      have h0 : HasLaw (M n · i j) (bernoulliMeasure 1 (-1) q) (P n) := M_rademacher n i j
      have h := MathlibExt.Probability.RandomBernoulliMatrices.HasLaw.affine_bernoulli h0
        (1 / 2) (1 / 2)
      rw [show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num,
        show (1 / 2 : ℝ) * -1 + 1 / 2 = 0 by norm_num] at h
      exact h
    have : IsProbabilityMeasure (P n) := (hBlaw ⟨0, hn0⟩ ⟨0, hn0⟩).isProbabilityMeasure
    have h := measureReal_det_eq_zero_le hn0 (s := -(1 / 2))
      (fun t ht => hA n hn (Ω n) (mΩ n) (P n) B hBind hBlaw (-(1 / 2))
        ⟨by norm_num, by norm_num⟩ t ht) hC
    -- `det M = 0 ↔ det (B - J / 2) = 0`, since `B - J / 2 = M / 2`.
    have hdet : ∀ ω, (M n ω).det = 0 ↔ (B ω + of (fun _ _ ↦ -(1 / 2 : ℝ))).det = 0 := by
      intro ω
      have hsm : B ω + of (fun _ _ ↦ -(1 / 2 : ℝ)) = (1 / 2 : ℝ) • M n ω := by
        ext i j
        change 1 / 2 * M n ω i j + 1 / 2 + -(1 / 2) = (1 / 2 : ℝ) * M n ω i j
        ring
      rw [hsm, det_smul]
      simp
    have hset : {ω | (M n ω).det = 0} = {ω | (B ω + of (fun _ _ ↦ -(1 / 2 : ℝ))).det = 0} :=
      Set.ext fun ω => hdet ω
    rw [hset]
    have hq : ((q : ℝ)) = 1 / 2 := rfl
    rw [hq] at h
    convert h using 2
    norm_num

end RandomBernoulliMatrices

end MathlibExt.Probability.RandomBernoulliMatricesWanted
