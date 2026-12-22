/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Implementing spherical score differences with a three-label audit

The spherical score of a probability report $p$ on three labels is $p/\lVert p\rVert$, a
nonnegative unit vector. The theorem `caps` is stated for all nonnegative unit vectors, used
directly as score vectors.
-/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SphericalAuditCap
open Finset

/-- **Expected check after the audit records a label.** There are three labels. For every
real $e$, every $f : \mathrm{Fin}\,3 \to \mathbb{R}$ and every label $i$,
`expected e f i` $= (1-3e)f_i + e\sum_j f_j = (1-2e)f_i + e\sum_{j\ne i} f_j$.
For $0 \le e \le 1/2$, if $f_j$ is the check paid on observed label $j$, this is the expected
check when $i$ is true and the audit records each other label with probability $e$ and $i$
with probability $1-2e$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.6, p. 298, asks about the spherical
score. The audit and checks are specified here. -/
def expected (e : ℝ) (f : Fin 3 → ℝ) (i : Fin 3) := (1 - 3 * e) * f i + e*∑ j, f j

/-- **Sharp audit scales on nonnegative unit vectors and on pure reports.**
Suppose $0<e<1/3$, and let $D = 1-3e$ and $M = 1-e+\sqrt{2}e$. For a set $P$ of vectors
$x : \mathrm{Fin}\,3 \to \mathbb{R}$, call a scale $c$ feasible on $P$ when some choice of
checks $F(x) \in [0,1]^3$ for each $x \in P$ satisfies
`expected e (F x) i - expected e (F y) i = c * (x i - y i)` for all $x, y \in P$ and every
label $i$. For every $c \ge 0$: $c$ is feasible on the nonnegative unit vectors (nonnegative
entries whose squares sum to one) exactly when $cM \le D$, and $c$ is feasible on the pure
reports (the standard basis vectors) exactly when $c \le D$. Moreover $0 < D/M < D$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.6, p. 298, poses the propriety
question. The two sharp scale tests with noisy records are derived here. -/
-- In the proof, the binding comparison on unit vectors is between a sure label `![1, 0, 0]`
-- and the even split `![0, √2 / 2, √2 / 2]` over the two other labels.
theorem caps (e : ℝ) (err : e ∈ Set.Ioo (0 : ℝ) (1 / 3)) :
    let sphere := fun x : Fin 3 → ℝ => (∀ i, 0≤x i) ∧ ∑ i, (x i) ^ 2=1
    let pure := fun x : Fin 3 → ℝ => ∃ j : Fin 3,∀ i, x i=if i=j then 1 else 0
    let feasible := fun (P : (Fin 3 → ℝ) → Prop) (c : ℝ) =>
      ∃ F : (Fin 3 → ℝ) → Fin 3 → ℝ, (∀ x, P x → ∀ i, F x i ∈ Set.Icc 0 1) ∧
        ∀ x y, P x → P y → ∀ i, expected e (F x) i - expected e (F y) i=c * (x i - y i)
    let D := 1 - 3 * e; let M := 1 - e + e * Real.sqrt 2
    (∀ c≥0, (feasible sphere c ↔ c * M≤D) ∧ (feasible pure c ↔ c≤D)) ∧
      0<D / M ∧ D / M<D := by
  intro sphere pure feasible D M; have ep := err.1; have dp : 0<D := by dsimp [D]; linarith [err.2]
  have en : 0≤1 - e := by linarith [err.2]
  let R := Real.sqrt 2
  have nn : 0≤R := Real.sqrt_nonneg _; have rr : R ^ 2=2 := Real.sq_sqrt (by norm_num)
  have gt : 1<R := by by_contra! h; nlinarith only [rr, mul_self_le_mul_self nn h]
  have mp : 1<M := by dsimp [M]; nlinarith only [mul_pos ep (sub_pos.mpr gt)]
  let raw := fun (x : Fin 3 → ℝ) i => x i - e*∑ j, x j
  have inv f i : expected e f i - e * (∑ j, expected e f j)=D * f i := by
    dsimp [expected, D]; simp only [Fin.sum_univ_three, Fin.isValue]; ring
  have diff c P (h : feasible P c) x y (px : P x) (py : P y) i :
      c * (raw x i - raw y i)≤D := by
    obtain ⟨F, box, test⟩ := h
    have sum := Finset.sum_congr (show (univ : Finset (Fin 3))=univ from rfl)
      (fun j _ => test x y px py j)
    rw [sum_sub_distrib,← mul_sum, sum_sub_distrib] at sum
    have id : c * (raw x i - raw y i)=D * (F x i - F y i) := by
      dsimp [raw]; linear_combination -(test x y px py i) + e * sum + inv (F x) i - inv (F y) i
    rw [id]; nlinarith only [mul_le_mul_of_nonneg_left (box x px i).2 dp.le,
      mul_nonneg dp.le (box y py i).1]
  have build c (cn : 0≤c) P lo hi (box : ∀ x, P x → ∀ i, lo≤raw x i ∧ raw x i≤hi)
      (scale : c * (hi - lo)≤D) : feasible P c := by
    let F := fun x i => c * (raw x i - lo) / D
    have val x i : expected e (F x) i=c * x i - c * lo / D := by
      have dne : 1 - 3 * e≠0 := dp.ne'
      dsimp [expected, F, raw, D]; simp only [Fin.sum_univ_three, Fin.isValue]
      field_simp [dne]; ring
    refine ⟨F, ?_, ?_⟩
    · intro x hx i; obtain ⟨l, r⟩ := box x hx i
      exact ⟨div_nonneg (mul_nonneg cn (sub_nonneg.mpr l)) dp.le,
        (div_le_one dp).2 (by nlinarith only [scale, mul_le_mul_of_nonneg_left r cn])⟩
    · intro x y _ _ i; rw [val, val]; ring
  let u : Fin 3 → ℝ := ![1, 0, 0]; let v : Fin 3 → ℝ := ![0, 1, 0]
  let w : Fin 3 → ℝ := ![0, R / 2, R / 2]
  have xu : sphere u := by
    constructor
    · intro i; fin_cases i <;> norm_num [u]
    · norm_num [u, Fin.sum_univ_three]
  have xw : sphere w := by
    constructor
    · intro i; fin_cases i <;> dsimp [w] <;> linarith
    · simp [w, Fin.sum_univ_three]; nlinarith only [rr]
  have pu : pure u := ⟨0, fun i => by fin_cases i <;> norm_num [u]⟩
  have pv : pure v := ⟨1, fun i => by fin_cases i <;> norm_num [v]⟩
  refine ⟨?_, div_pos dp (by linarith), (div_lt_iff₀ (by linarith)).2 ?_⟩
  · intro c cn; constructor
    · constructor
      · intro f; have h := diff _ _ f u w xu xw 0
        norm_num [raw, u, w, Fin.sum_univ_three] at h; dsimp only [M]; dsimp [R] at h
        nlinarith only [h]
      · intro ok
        apply build c cn sphere (-e * R) (1 - e) _ (by dsimp [M, R] at *; nlinarith only [ok])
        intro x hx i; obtain ⟨npos, sum⟩ := hx
        simp only [Fin.sum_univ_three, Fin.isValue] at sum
        have bound a b c (aa : 0≤a) (bb : 0≤b) (cc : 0≤c) (s : a ^ 2 + b ^ 2 + c ^ 2=1) :
            -e * R≤a - e * (a + b + c) ∧ a - e * (a + b + c)≤1 - e := by
          have bc : b + c≤R := by
            by_contra! bad
            nlinarith only [rr, s, sq_nonneg a, sq_nonneg (b - c), mul_self_lt_mul_self nn bad]
          have cap : a≤1 := by
            by_contra! bad
            nlinarith only [s, sq_nonneg b, sq_nonneg c, mul_self_lt_mul_self zero_le_one bad]
          constructor <;> nlinarith only [mul_le_mul_of_nonneg_left bc ep.le, mul_nonneg en aa,
            mul_le_mul_of_nonneg_left cap en, mul_nonneg ep.le bb, mul_nonneg ep.le cc]
        dsimp [raw]; simp only [Fin.sum_univ_three, Fin.isValue]; fin_cases i
        all_goals first | exact bound _ _ _ (npos 0) (npos 1) (npos 2) sum |
          have b := bound _ _ _ (npos 1) (npos 0) (npos 2) (by linarith only [sum]);
          simpa [add_assoc, add_comm, add_left_comm] using b |
          have b := bound _ _ _ (npos 2) (npos 0) (npos 1) (by linarith only [sum]);
          simpa [add_assoc, add_comm, add_left_comm] using b
    · constructor
      · intro f; have h := diff _ _ f u v pu pv 0
        simpa [raw, u, v, Fin.sum_univ_three] using h
      · intro ok; apply build c cn pure (-e) (1 - e) _ (by nlinarith only [ok])
        rintro x ⟨j, eq⟩ i
        have sum : (∑ k, x k)=1 := by simp_rw [eq]; simp
        dsimp [raw]; rw [sum, eq]; split_ifs <;> constructor <;> linarith
  · nlinarith only [mul_pos dp (sub_pos.mpr mp)]

end MathlibExt.GameTheory.SphericalAuditCap
