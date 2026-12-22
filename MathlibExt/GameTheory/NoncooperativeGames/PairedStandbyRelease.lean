/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Releasing a standby reservation at repeated reviews -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedStandbyRelease

/-- **Expected return of the focal claimant at a review**,
$(1-a)(1-p)+a\,(2(1-p)+p(u-c))$. Two claimants independently choose whether to
stay. If just one stays it earns two units and the other gets nothing; two releases
earn one unit each. If both stay each pays $c$ and receives the continuation value
$u$. When the focal claimant stays with probability $a$ and the other independently
with probability $p$, this is the focal claimant's expected payoff. The same formula
is used for all real $a$ and $p$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, evaluates payoffs at later
decisions before earlier ones. The simultaneous review protocol is specified here. -/
def payoff (c u a p : ℝ) := (1 - a) * (1 - p) + a * (2 * (1 - p) + p * (u - c))

/-- **Symmetric equilibria of a standby review and the iterates of its value map.**
For $c>0$ put $p(u)=1$ and $f(u)=u-c$ when $u\ge c$, and $p(u)=1/(1+c-u)$ and
$f(u)=(c-u)/(1+c-u)$ when $u<c$, and let $r=(2+c-\sqrt{4+c^2})/2$ (the stationary
rent). For every real continuation value $u$, a real $z$ is a symmetric
equilibrium ($z\in[0,1]$ and no $a\in[0,1]$ has a larger `payoff c u a z` than
$a=z$) exactly when $z=p(u)$, and `payoff c u (p u) (p u)` equals $f(u)$. For
every integer $k\ge0$ and $0\le u<c$, $f^{k}(kc+u)=u$, and $p(kc+u)=1$ exactly
when $k>0$. The rent satisfies $0<r<c$ and $f(r)=r$. For $0\le u<c$, $f(u)<r$
exactly when $u>r$, and $f(u)>r$ exactly when $u<r$. For all $n$ and $0\le u<c$,
$|f^{2n}(u)-r|\,(1+c)^{2n}\le|u-r|$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, motivates evaluation from
continuations. The symmetric mixing law and finite-horizon error bound are derived here. -/
theorem reviews (c : ℝ) (cost : 0 < c) :
    let p := fun u => if c≤u then 1 else 1 / (1 + c - u)
    let f := fun u => if c≤u then u - c else (c - u) / (1 + c - u)
    let rent := (2 + c - Real.sqrt (4 + c ^ 2)) / 2
    (∀ u z, (z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1,
      payoff c u a z≤payoff c u z z) ↔ z=p u) ∧ (∀ u, payoff c u (p u) (p u)=f u) ∧
      (∀ k : ℕ,∀ u ∈ Set.Ico (0 : ℝ) c, f^[k] (k * c + u)=u ∧
        (p (k * c + u)=1 ↔ 0<k)) ∧ rent ∈ Set.Ioo (0 : ℝ) c ∧ f rent=rent ∧
      (∀ u ∈ Set.Ico (0 : ℝ) c, (f u<rent ↔ rent<u) ∧ (rent<f u ↔ u<rent)) ∧
      ∀ n : ℕ,∀ u ∈ Set.Ico (0 : ℝ) c, |f^[2 * n] u - rent| * (1 + c) ^ (2 * n)≤|u - rent| := by
  intro p f rent
  have br u z (unit : z ∈ Set.Icc (0 : ℝ) 1) :
      (∀ a ∈ Set.Icc (0 : ℝ) 1, payoff c u a z≤payoff c u z z) ↔
        (z=1 ∧ 0≤1 - z * (1 + c - u)) ∨ 1 - z * (1 + c - u)=0 := by
    have diff a : payoff c u z z - payoff c u a z=(z - a) * (1 - z * (1 + c - u)) := by
      dsimp [payoff]; ring
    constructor
    · intro ok; rcases lt_trichotomy (1 - z * (1 + c - u)) 0 with down|eq|up
      · have v := ok 0 ⟨le_rfl, zero_le_one⟩; have d := diff 0
        have eqz : z=0 := by
            by_contra! nz; have h := lt_of_le_of_ne unit.1 (Ne.symm nz)
            nlinarith only [v, d, mul_neg_of_pos_of_neg h down]
        rw [eqz] at down; linarith
      · exact Or.inr eq
      · have v := ok 1 ⟨zero_le_one, le_rfl⟩
        left; refine ⟨?_, up.le⟩; by_contra! nz; have h := lt_of_le_of_ne unit.2 nz
        nlinarith only [v, diff 1, mul_neg_of_neg_of_pos (sub_neg.mpr h) up]
    · rintro (⟨rfl, nonneg⟩|eq) a ha
      · nlinarith only [diff a, mul_nonneg (sub_nonneg.mpr ha.2) nonneg]
      · have e := diff a; rw [eq, mul_zero] at e; linarith only [e]
  have solve u z : (z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1,
      payoff c u a z≤payoff c u z z) ↔ z=p u := by
    by_cases hi : c≤u
    · dsimp [p]; rw [ite_eq_left hi]; constructor
      · rintro ⟨iz, yes⟩; rcases (br _ _ iz).1 yes with h | h
        · exact h.1
        · obtain ⟨nn, le⟩ := iz; by_contra! ne; have lt := lt_of_le_of_ne le ne
          nlinarith only [h, lt, mul_nonneg nn (sub_nonneg.mpr hi)]
      · rintro rfl; have iz : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
        exact ⟨iz, (br _ _ iz).2 (Or.inl ⟨rfl, by linarith⟩)⟩
    · dsimp [p]; rw [ite_eq_right hi]; have den : 1<1 + c - u := by linarith
      constructor
      · rintro ⟨iz, yes⟩; rcases (br _ _ iz).1 yes with ⟨rfl, h⟩|h
        · linarith only [h, den]
        · exact (eq_div_iff (by linarith : 1 + c - u≠0)).2 (by linarith only [h])
      · rintro rfl; have pos : 0<1 + c - u := by linarith
        have iz : 1 / (1 + c - u) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one pos).2 den.le⟩
        exact ⟨iz, (br _ _ iz).2 (Or.inr (by field_simp; ring))⟩
  have value u : payoff c u (p u) (p u)=f u := by
    dsimp [p, f, payoff]; split_ifs with hi
    · ring
    · have den : 0<1 + c - u := by linarith
      field_simp [den.ne']; ring
  have forced k u (iu : u ∈ Set.Ico (0 : ℝ) c) : f^[k] (k * c + u)=u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply]; push_cast
      have h : c≤((k : ℝ) + 1) * c + u := by
        nlinarith only [iu.1, mul_nonneg (Nat.cast_nonneg k) cost.le]
      have e : f (((k : ℝ) + 1) * c + u)=k * c + u := by dsimp [f]; rw [ite_eq_left h]; ring
      rw [e, ih]
  have sqrtPos := Real.sqrt_nonneg (4 + c ^ 2)
  have sq := Real.sq_sqrt (by positivity : 0≤4 + c ^ 2)
  have r : rent ∈ Set.Ioo (0 : ℝ) c := by
    dsimp [rent]; constructor <;> nlinarith [sq_nonneg (Real.sqrt (4 + c ^ 2) - (2 + c)),
      sq_nonneg (Real.sqrt (4 + c ^ 2) - (2 - c))]
  have fixed : f rent=rent := by
    dsimp only [f]; rw [ite_eq_right r.2.not_ge]
    apply (div_eq_iff (by linarith [r.2] : 1 + c - rent≠0)).2
    dsimp [rent]; nlinarith only [sq]
  have carry u (iu : u ∈ Set.Ico (0 : ℝ) c) : f u ∈ Set.Ico (0 : ℝ) c := by
    dsimp [f]; rw [ite_eq_right iu.2.not_ge]; have den : 0<1 + c - u := by linarith [iu.2]
    refine ⟨div_nonneg (sub_nonneg.mpr iu.2.le) den.le, (div_lt_iff₀ den).2 ?_⟩
    nlinarith only [iu.1, mul_pos cost (sub_pos.mpr iu.2)]
  have flip u (iu : u ∈ Set.Ico (0 : ℝ) c) :
      (f u - rent) * ((1 + c - u) * (1 + c - rent))=rent - u := by
    nth_rw 1 [← fixed]; dsimp only [f]; rw [ite_eq_right iu.2.not_ge, ite_eq_right r.2.not_ge]
    have du : 0<1 + c - u := by linarith [iu.2]
    have dr : 0<1 + c - rent := by linarith [r.2]
    field_simp [du.ne', dr.ne']; ring
  have pair u (iu : u ∈ Set.Ico (0 : ℝ) c) : |f (f u) - rent| * (1 + c) ^ 2≤|u - rent| := by
    have e := flip _ iu; have v := flip _ (carry _ iu)
    have scale x (ix : x ∈ Set.Ico (0 : ℝ) c) :
        (1 + c - x) * (1 + c - f x)=1 + c + c * (c - x) := by
      dsimp [f]; rw [ite_eq_right ix.2.not_ge]
      have dx : 0<1 + c - x := by linarith [ix.2]
      field_simp [dx.ne']; ring
    have sw := scale rent ⟨r.1.le, r.2⟩; rw [fixed] at sw
    have d := scale u iu
    have sqr : (1 + c - rent) ^ 2=1 + c + c * (c - rent) := by linarith only [sw]
    have id : (f (f u) - rent) * ((1 + c + c * (c - u)) * (1 + c + c * (c - rent)))=u - rent := by
      rw [← d,← sqr]; linear_combination v * ((1 + c - u) * (1 + c - rent)) - e
    have NN x (ix : x≤c) : 1 + c≤1 + c + c * (c - x) := by
      nlinarith only [mul_nonneg cost.le (sub_nonneg.mpr ix)]
    have cp : 0≤1 + c := by linarith
    have bound := mul_le_mul (NN u iu.2.le) (NN rent r.2.le) cp (cp.trans (NN u iu.2.le))
    have nonneg := mul_nonneg (cp.trans (NN u iu.2.le)) (cp.trans (NN rent r.2.le))
    have mag := congrArg abs id; rw [abs_mul, abs_of_nonneg nonneg] at mag
    rw [pow_two]; exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans_eq mag
  refine ⟨fun u z => solve u z, fun u => value u, ?_, r, fixed, ?_, ?_⟩
  · intro k u iu; refine ⟨forced k _ iu, ?_⟩; cases k with
    | zero => simp [p, iu.2.not_ge]; linarith [iu.2]
    | succ k => simp only [Nat.succ_pos, iff_true]; dsimp [p]; apply ite_eq_left
                push_cast; nlinarith only [iu.1, mul_nonneg (Nat.cast_nonneg k) cost.le]
  · intro u iu; have e := flip _ iu
    have pp : 0<(1 + c - u) * (1 + c - rent) := by apply mul_pos <;> linarith [iu.2, r.2]
    have rel : f u - rent=(rent - u) / ((1 + c - u) * (1 + c - rent)) := (eq_div_iff pp.ne').2 e
    constructor
    · rw [← sub_neg, rel, div_lt_iff₀ pp, zero_mul, sub_neg]
    · rw [← sub_pos, rel, div_pos_iff_of_pos_right pp, sub_pos]
  · intro n; induction n with
    | zero => simp
    | succ n ih =>
      intro u iu; rw [Nat.mul_succ, Function.iterate_add_apply]
      change |f^[2 * n] (f (f u)) - rent| * (1 + c) ^ (2 * n + 2)≤_
      rw [pow_add,← mul_assoc]
      have h := ih _ (carry _ (carry _ iu))
      exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (pair _ iu)

end MathlibExt.GameTheory.PairedStandbyRelease
