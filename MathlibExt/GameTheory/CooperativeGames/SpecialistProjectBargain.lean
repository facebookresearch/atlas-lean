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

/-! # Project specialization and randomization in bargaining -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SpecialistProjectBargain
open Finset

/-- **The two utilities of a realized specialist project.** For a real scale $z$, one
partner gets $z$ and the other's output is $1-z^2$. A true flag puts the first partner
on residual output, giving the pair $(1-z^2, z)$, and a false flag puts the second
there, giving $(z, 1-z^2)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, takes feasible utilities
as bargaining input. The two project technologies are specified here. -/
def project (flag : Bool) (z : ℝ) : ℝ × ℝ := if flag then (1 - z ^ 2, z) else (z, 1 - z ^ 2)

private theorem commonFace (flag : Bool) (z : ℝ) :
    (project flag z).1 + (project flag z).2≤5 / 4 ∧
    ((project flag z).1 + (project flag z).2=5 / 4 ↔ z=1 / 2) := by
  have id : (project flag z).1 + (project flag z).2=5 / 4 - (z - 1 / 2) ^ 2 := by
    cases flag <;> dsimp [project] <;> ring
  rw [id]; refine ⟨by linarith only [sq_nonneg (z - 1 / 2)], ?_⟩; constructor
  · intro eq; apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp; linarith only [eq]
  · rintro rfl; norm_num

private theorem tiltedFace (t z : ℝ) (tp : 0 < t) (th : t < 1 / 2)
    (iz : z ∈ Set.Icc (0 : ℝ) 1) (flag : Bool) :
    (project flag z).1 + 2 * t * (project flag z).2≤1 + t ^ 2 ∧
      ((project flag z).1 + 2 * t * (project flag z).2=1 + t ^ 2 ↔ flag=true ∧ z=t) := by
  cases flag
  · dsimp [project]; have strict : z + 2 * t * (1 - z ^ 2)<1 + t ^ 2 := by
      by_cases short : z≤3 / 4
      · have base : z + (1 - z ^ 2)≤5 / 4 := by nlinarith only [sq_nonneg (z - 1 / 2)]
        nlinarith only [mul_le_mul_of_nonneg_left base (by linarith : 0≤2 * t),
          mul_le_mul_of_nonneg_left short (by linarith : 0≤1 - 2 * t),
          sq_pos_of_ne_zero (sub_ne_zero.mpr th.ne)]
      · rcases lt_or_eq_of_le iz.2 with lt|rfl
        · have nn : 0≤1 - z ^ 2 := by nlinarith only [pow_le_pow_left₀ iz.1 iz.2 2]
          have le : 1 - z ^ 2≤2 * (1 - z) := by nlinarith only [sq_nonneg (1 - z)]
          have small := mul_pos (sub_pos.mpr lt) (show 0<4 * z - 3 by linarith only [short])
          nlinarith only [pow_le_pow_left₀ nn le 2, small, sq_nonneg (t - (1 - z ^ 2))]
        · nlinarith only [sq_pos_of_pos tp]
    exact ⟨strict.le, by simp [strict.ne]⟩
  · dsimp [project]; refine ⟨by nlinarith only [sq_nonneg (z - t)], ?_⟩
    constructor
    · intro h; have zero : (z - t) ^ 2=0 := by nlinarith only [h]
      exact ⟨rfl, sub_eq_zero.mp (sq_eq_zero_iff.mp zero)⟩
    · rintro ⟨_, rfl⟩; ring

private theorem productBound (x y k t : ℝ) (xn : 0 ≤ x) (yn : 0 ≤ y) (kp : 0 < k) (tp : 0 < t)
    (limit : x + k * y ≤ 2 * k * t) :
    x * y≤k * t ^ 2 ∧ (x * y=k * t ^ 2 ↔ x + k * y=2 * k * t ∧ y=t) := by
  have sq := pow_le_pow_left₀ (add_nonneg xn (mul_nonneg kp.le yn)) limit 2
  have err := sq_nonneg (x - k * y)
  constructor
  · apply (mul_le_mul_iff_left₀ kp).1; nlinarith only [sq, err]
  · constructor
    · intro eq; have diff : (x - k * y) ^ 2=0 := by
        nlinarith only [sq, err, congrArg (fun v : ℝ => k * v) eq]
      have e := sub_eq_zero.mp (sq_eq_zero_iff.mp diff)
      have pow : y ^ 2=t ^ 2 := by apply mul_left_cancel₀ kp.ne'; rw [e] at eq; nlinarith only [eq]
      have yt := (sq_eq_sq₀ yn tp.le).1 pow; exact ⟨by rw [e, yt]; ring, yt⟩
    · rintro ⟨line, rfl⟩; have e : x=k * y := by linarith only [line]
      rw [e]; ring

/-- **An outside option first changes the lottery weights, then removes the lottery.**
Suppose the first partner gets $0≤d<1$ on disagreement and the second gets zero.
A finite lottery has nonnegative weights summing to one and chooses, in each state,
a mode and a scale in $[0,1]$ for `project`. Only lotteries giving the first partner
an expected utility $X$ of at least $d$ are compared, and the product is
$(X-d)Y$, where $Y$ is the second partner's expected utility. Let $t=\sqrt{(1-d)/3}$.
The product never exceeds $W$, where $W=((5/4-d)/2)^2$ for $d≤1/4$ and $W=2t^3$ for
$d>1/4$. For $d≤1/4$ a lottery attains $W$ exactly when all its positive-mass projects
use scale $1/2$ and it places the first partner on residual output with total
probability $1/2+2d$. For $d>1/4$ a lottery attains $W$ exactly when every
positive-mass project places the first partner on residual output at scale $t$.
In both regimes some lottery with two states, allowing zero mass, attains $W$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, gives the product above
disagreement. The global optimum and all attaining project supports are derived here. -/
theorem agreement (d : ℝ) (outside : d ∈ Set.Ico (0 : ℝ) 1) :
    let t := Real.sqrt ((1 - d) / 3); let g := (5 / 4 - d) / 2
    let W := if d≤1 / 4 then g ^ 2 else 2 * t ^ 3
    let X := fun {n : ℕ} (w : Fin n → ℝ) (b : Fin n → Bool) (z : Fin n → ℝ) =>
      ∑ i, w i * (project (b i) (z i)).1
    let Y := fun {n : ℕ} (w : Fin n → ℝ) (b : Fin n → Bool) (z : Fin n → ℝ) =>
      ∑ i, w i * (project (b i) (z i)).2
    let law := fun {n : ℕ} (w : Fin n → ℝ) (b : Fin n → Bool) (z : Fin n → ℝ) =>
      (∀ i, 0≤w i ∧ z i ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ i, w i)=1 ∧ d≤X w b z
    let support := fun {n : ℕ} (w : Fin n → ℝ) (b : Fin n → Bool) (z : Fin n → ℝ) =>
      if d≤1 / 4 then (∀ i, 0<w i → z i=1 / 2) ∧ (∑ i, if b i then w i else 0)=1 / 2 + 2 * d
      else ∀ i, 0<w i → b i=true ∧ z i=t
    (∀ {n : ℕ} (w : Fin n → ℝ) b z, law w b z → (X w b z - d) * Y w b z≤W ∧
      ((X w b z - d) * Y w b z=W ↔ support w b z)) ∧
      ∃ (w : Fin 2 → ℝ) (b : Fin 2 → Bool) (z : Fin 2 → ℝ),
        law w b z ∧ (X w b z - d) * Y w b z=W := by
  classical
  intro t g W X Y law support
  have tp : 0<t := Real.sqrt_pos.2 (by linarith only [outside.2])
  have ts : t ^ 2=(1 - d) / 3 := Real.sq_sqrt (by linarith only [outside.2])
  have tu : t≤1 := by nlinarith only [tp, ts, outside.1, sq_nonneg (t - 1)]
  have gp : 0<g := by dsimp [g]; linarith only [outside.2]
  have result {n : ℕ} (w : Fin n → ℝ) b z (legal : law w b z) :
      (X w b z - d) * Y w b z≤W ∧ ((X w b z - d) * Y w b z=W ↔ support w b z) := by
    obtain ⟨box, unit, ir⟩ := legal; let U := X w b z; let V := Y w b z
    have un : 0≤U - d := sub_nonneg.mpr ir
    have vn : 0≤V := by
      apply sum_nonneg; intro i _; apply mul_nonneg (box i).1; dsimp [project]
      split_ifs
      · exact (box i).2.1
      · nlinarith only [pow_le_pow_left₀ (box i).2.1 (box i).2.2 2]
    have line k C (h : ∀ i, (project (b i) (z i)).1 + k * (project (b i) (z i)).2≤C) :
        U + k * V≤C ∧ (U + k * V=C ↔ ∀ i, 0<w i →
          (project (b i) (z i)).1 + k * (project (b i) (z i)).2=C) := by
      let v := fun i => (project (b i) (z i)).1 + k * (project (b i) (z i)).2
      have id : U + k * V=∑ i, w i * v i := by
        dsimp [U, V, X, Y, v]; rw [mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro i _; ring
      have cap : (∑ i, w i * C)=C := by rw [← sum_mul, unit, one_mul]
      have le i := mul_le_mul_of_nonneg_left (h i) (box i).1
      rw [id]; refine ⟨(sum_le_sum (fun i _ => le i)).trans_eq cap, ?_⟩
      rw [← cap, sum_eq_sum_iff_of_le (fun i _ => le i)]
      constructor
      · intro e i pos; have q := e i (mem_univ i)
        exact mul_left_cancel₀ pos.ne' (by simpa [cap] using q)
      · intro e i _; rcases (box i).1.eq_or_lt with zero|pos
        · rw [← zero]; simp
        · change w i * v i=w i * C; rw [show v i=C from (e i pos).trans cap]
    by_cases small : d≤1 / 4
    · have h i := commonFace (b i) (z i)
      obtain ⟨le, face⟩ := line 1 (5 / 4) (fun i => by simpa using (h i).1)
      have bnd : U - d + 1 * V≤2 * 1 * g := by dsimp [g]; linarith only [le]
      obtain ⟨best, when⟩ := productBound _ _ _ _ un vn zero_lt_one gp bnd
      let P := ∑ i, if b i then w i else 0
      have read (s : ∀ i, 0<w i → z i=1 / 2) : V=3 / 4 - P / 4 := by
        have pt i : w i * (project (b i) (z i)).2=w i * (3 / 4) - (if b i then w i else 0) / 4 := by
          rcases (box i).1.eq_or_lt with zero|pos
          · rw [← zero]; split_ifs <;> ring
          · rw [s i pos]; cases b i <;> dsimp [project] <;> ring
        change (∑ i, w i * (project (b i) (z i)).2)=_; simp_rw [pt]
        rw [sum_sub_distrib,← sum_div,← sum_mul, unit]; ring
      change (U - d) * V≤W ∧ ((U - d) * V=W ↔ _); dsimp only [W, support]
      rw [ite_eq_left small, ite_eq_left small]
      refine ⟨by linarith only [best], ?_⟩
      constructor
      · intro e; obtain ⟨l, v⟩ := when.1 (by linarith only [e])
        have eqs := face.1 (by dsimp [g] at l; linarith only [l])
        have s i (pos : 0<w i) := (h i).2.1 (by simpa using eqs i pos)
        refine ⟨s, ?_⟩; have prob := read s; dsimp [g] at v; change P=_; linarith only [prob, v]
      · rintro ⟨s, p⟩; change P=1 / 2 + 2 * d at p
        have v : V=g := by dsimp [g]; linarith only [read s, p]
        have l := face.2 fun i pos => by simpa using (h i).2.2 (s i pos)
        have e := when.2 ⟨by dsimp [g]; linarith only [l], v⟩; linarith only [e]
    · have th : t<1 / 2 := (sq_lt_sq₀ tp.le (by norm_num)).1 (by nlinarith only [ts, small])
      have h i := tiltedFace t (z i) tp th (box i).2 (b i)
      obtain ⟨le, face⟩ := line (2 * t) (1 + t ^ 2) fun i => (h i).1
      have bound : U - d + (2 * t) * V≤2 * (2 * t) * t := by nlinarith only [le, ts]
      obtain ⟨best, when⟩ := productBound _ _ _ _ un vn (by positivity : 0<2 * t) tp bound
      change (U - d) * V≤W ∧ ((U - d) * V=W ↔ _); dsimp only [W, support]
      rw [ite_eq_right small, ite_eq_right small]
      refine ⟨by nlinarith only [best], ?_⟩; constructor
      · intro e; obtain ⟨l, _⟩ := when.1 (by nlinarith only [e])
        exact fun i pos => (h i).2.1 ((face.1 (by nlinarith only [l, ts])) i pos)
      · intro s; have l := face.2 fun i pos => (h i).2.2 (s i pos)
        have v : V=t := by
          have pt i : w i * (project (b i) (z i)).2=w i * t := by
            rcases (box i).1.eq_or_lt with zero|pos
            · rw [← zero]; ring
            · obtain ⟨bb, zz⟩ := s i pos; rw [bb, zz]; rfl
          change (∑ i, w i * (project (b i) (z i)).2)=_; simp_rw [pt]; rw [← sum_mul, unit, one_mul]
        have e := when.2 ⟨by nlinarith only [l, ts], v⟩; nlinarith only [e]
  refine ⟨result, ?_⟩; by_cases small : d≤1 / 4
  · let P := 1 / 2 + 2 * d; let w : Fin 2 → ℝ := ![1 - P, P]; let b : Fin 2 → Bool := ![false, true]
    let z := fun _ : Fin 2 => (1 / 2 : ℝ)
    have pn : 0≤P := by dsimp [P]; linarith only [outside.1]
    have pu : P≤1 := by dsimp [P]; linarith only [small]
    have legal : law w b z := by
      refine ⟨?_, ?_, ?_⟩
      · intro i; fin_cases i <;> dsimp [w, z] <;> constructor <;> norm_num <;> linarith
      · simp [w, Fin.sum_univ_succ]
      · dsimp [X, w, b, z, project, P]; simp [Fin.sum_univ_succ]; linarith only [small]
    refine ⟨w, b, z, legal, (result w b z legal).2.2 ?_⟩
    dsimp [support]; rw [ite_eq_left small]; constructor
    · intro i _; rfl
    · simp [Fin.sum_univ_succ, b, w, P]
  · let w := fun _ : Fin 2 => (1 / 2 : ℝ); let b := fun _ : Fin 2 => true
    let z := fun _ : Fin 2 => t
    have legal : law w b z := by
      refine ⟨fun _ => ⟨by norm_num,⟨tp.le, tu⟩⟩, by norm_num [w, Fin.sum_univ_succ], ?_⟩
      dsimp [X, w, b, z, project]; simp; nlinarith only [ts, outside.2]
    refine ⟨w, b, z, legal, (result w b z legal).2.2 ?_⟩; dsimp [support]; rw [ite_eq_right small]
    intro i _; exact ⟨rfl, rfl⟩

end MathlibExt.GameTheory.SpecialistProjectBargain
