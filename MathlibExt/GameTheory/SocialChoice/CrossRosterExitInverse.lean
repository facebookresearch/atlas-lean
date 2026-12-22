/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Inverting aggregate departures from cross-roster incumbent contests

Turnover is observed by incumbent, without a breakdown by challenger.
-/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CrossRosterExitInverse
open Finset

/-- **An incumbent's probability of losing office at one review.** For a finite roster $J$,
real numbers $q_j, y_j$ and a real $u$, `exitRate q y u` $=\sum_j q_jy_j/(u+y_j)$, where a
term with $u+y_j=0$ counts as $0$. When the strengths $y_j$ and $u$ are positive and $q$ is
the opposing roster's part of an agenda, this is the probability that an incumbent of
strength $u$ loses office: a challenger is drawn from the agenda, a draw from the
incumbent's own roster cannot displace it, and opposing challenger $j$, drawn with
probability $q_j$, wins with probability $y_j/(u+y_j)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 13, p. 216, discusses pairwise contests.
The probabilistic challenge protocol and the aggregate observation are defined here. -/
def exitRate {J : Type*} [Fintype J] (q y : J → ℝ) (u : ℝ) := ∑ j, q j * y j / (u + y j)

private def share {J : Type*} [Fintype J] (r y : J → ℝ) (u : ℝ) := ∑ j, r j / (u + y j)
private def mass {I : Type*} [Fintype I] (p x : I → ℝ) (t : ℝ) := ∑ i, p i / (x i + t)
private def rate {I : Type*} [Fintype I] (p x : I → ℝ) (t : ℝ) := ∑ i, p i / (x i * (x i + t))

private theorem readout {J : Type*} [Fintype J] (r y : J → ℝ) (yp : ∀ j, 0 < y j) u :
    exitRate (fun j => r j / y j) y u = share r y u := by
  dsimp [exitRate, share]; apply sum_congr rfl; intro j _; rw [div_mul_cancel₀ _ (yp j).ne']

private theorem shifts {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (p x X : I → ℝ) (r y Y : J → ℝ) (pp : ∀ i, 0 < p i) (rp : ∀ j, 0 < r j)
    (xp : ∀ i, 0 < x i) (yp : ∀ j, 0 < y j) (Xp : ∀ i, 0 < X i) (Yp : ∀ j, 0 < Y j)
    (row : ∀ i, share r y (x i) = share r Y (X i)) (col : ∀ j, share p x (y j) = share p X (Y j)) :
    ∃ t, (∀ i, X i = x i + t) ∧ ∀ j, Y j = y j - t := by
  classical
  let K := fun i j => p i * (r j / (x i + y j) - r j / (X i + Y j))
  let U := fun i => X i - x i; let V := fun j => Y j - y j
  have rk i : ∑ j, K i j=0 := by
    dsimp [K]; rw [← mul_sum, sum_sub_distrib]; change p i * (share r y (x i) - share r Y (X i))=_
    rw [row, sub_self, mul_zero]
  have ck j : ∑ i, K i j=0 := by
    have id i : K i j=r j * (p i / (y j + x i) - p i / (Y j + X i)) := by
      dsimp [K]; rw [add_comm (y j), add_comm (Y j)]; ring
    simp_rw [id]; rw [← mul_sum, sum_sub_distrib]
    change r j * (share p x (y j) - share p X (Y j))=_
    rw [col, sub_self, mul_zero]
  let E := fun i j => (U i + V j) * K i j
  have id i j : E i j * ((x i + y j) * (X i + Y j))=p i * r j * (U i + V j) ^ 2 := by
    have z := add_pos (xp i) (yp j); have Z := add_pos (Xp i) (Yp j)
    dsimp [E, K, U, V]; field_simp [z.ne', Z.ne']; ring
  have pos i j := mul_pos (add_pos (xp i) (yp j)) (add_pos (Xp i) (Yp j))
  have nn i j : 0≤E i j := by
    apply (mul_le_mul_iff_left₀ (pos i j)).1; rw [zero_mul, id]
    exact mul_nonneg (mul_pos (pp i) (rp j)).le (sq_nonneg _)
  have bill : (∑ i,∑ j, E i j)=0 := by
    simp only [E, add_mul, sum_add_distrib,← mul_sum, rk, mul_zero, zero_add]
    rw [sum_comm]; simp only [← mul_sum, ck, mul_zero, sum_const_zero]
  have vanish i j : E i j=0 := by
    have sums := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => nn i j))).1 bill
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 (sums i (mem_univ i)) j (mem_univ j)
  have same i j : U i + V j=0 := by
    have h := id i j; rw [vanish, zero_mul] at h
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left (mul_pos (pp i) (rp j)).ne')
  let i₀ : I := Classical.choice inferInstance; let j₀ : J := Classical.choice inferInstance
  refine ⟨U i₀, ?_, ?_⟩
  · intro i; have eq : U i=U i₀ := by linarith only [same i j₀, same i₀ j₀]
    dsimp [U] at *; linarith only [eq]
  · intro j; have h := same i₀ j; dsimp [U, V] at *; linarith only [h]

private theorem slope {I : Type*} [Fintype I] [Nonempty I] (p x : I → ℝ)
    (pp : ∀ i, 0 < p i) (xp : ∀ i, 0 < x i) {s t : ℝ} (st : s < t) (ps : ∀ i, 0 < x i + s) :
    rate p x t < rate p x s := by
  apply sum_lt_sum_of_nonempty univ_nonempty; intro i _
  exact div_lt_div_of_pos_left (pp i) (mul_pos (xp i) (ps i))
    (mul_lt_mul_of_pos_left (by linarith only [st]) (xp i))

private theorem massChange {I : Type*} [Fintype I] (p x : I → ℝ) (xp : ∀ i, 0 < x i)
    (t : ℝ) (pt : ∀ i, 0 < x i + t) : mass p x t - mass p x 0= -t * rate p x t := by
  dsimp [mass, rate]; rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro i _
  rw [add_zero]; field_simp [(xp i).ne', (pt i).ne']; ring

private theorem bracket {I : Type*} [Fintype I] [Nonempty I] (p x : I → ℝ)
    (pp : ∀ i, 0 < p i) (xp : ∀ i, 0 < x i) : ∃ t < 0, (∀ i, 0 < x i + t) ∧ 1 < mass p x t := by
  classical
  obtain ⟨k, _, mk⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty x
  have least i : x k≤x i := by rw [← mk]; exact inf'_le _ (mem_univ i)
  let d := min (x k / 2) (p k / 2)
  have dp : 0<d := lt_min (half_pos (xp k)) (half_pos (pp k))
  let t := d - x k; have pt i : 0<x i + t := by dsimp [t]; linarith only [least i, dp]
  refine ⟨t, by dsimp [t]; linarith only [min_le_left (x k / 2) (p k / 2), xp k], pt, ?_⟩
  have big : 1<p k / (x k + t) := by
    apply (lt_div_iff₀ (pt k)).2; dsimp [t, d]
    linarith only [min_le_right (x k / 2) (p k / 2), pp k]
  exact big.trans_le (single_le_sum (fun i _ => (div_pos (pp i) (pt i)).le) (mem_univ k))

/-- **Two cross-roster agendas can have the same individual turnover rates, but not three.**
Let $I,J$ be finite nonempty rosters, with positive numbers $p_i,r_j$ totaling one and
positive strengths $x_i,y_j$ normalized so that $\sum_i p_i/x_i+\sum_j r_j/y_j=1$. Then:

1. For all real $A_i,B_j$, the conditions $\sum_i A_ix_i+\sum_j B_jy_j=1$ and
   $p_iB_jy_j/(x_i+y_j)=r_jA_ix_i/(x_i+y_j)$ for all $i,j$ hold if and only if
   $A_i=p_i/x_i$ for every $i$ and $B_j=r_j/y_j$ for every $j$.
2. Call $t$ feasible when $x_i+t>0$ for every $i$ and $y_j-t>0$ for every $j$, and put
   $G(t)=\sum_j \frac{r_j}{y_j(y_j-t)}-\sum_i \frac{p_i}{x_i(x_i+t)}$. There is exactly one
   feasible $t$ with $G(t)=0$, and $t=0$ exactly when $\sum_i p_i/x_i^2=\sum_j r_j/y_j^2$.
3. Call profiles $(X,Y)$ a fit when every $X_i$ and $Y_j$ is positive,
   $\sum_i p_i/X_i+\sum_j r_j/Y_j=1$, and with agenda shares $p_i/X_i$ and $r_j/Y_j$ every
   name has the same `exitRate` as under $(x,y)$: for every $i$,
   `exitRate (fun j => r j / Y j) Y (X i) = exitRate (fun j => r j / y j) y (x i)`, and for
   every $j$, `exitRate (fun i => p i / X i) X (Y j) = exitRate (fun i => p i / x i) x (y j)`.
   For the $t$ of item 2, the fits are exactly $(x,y)$ and $(x+t,\,y-t)$, which coincide
   when $t=0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 13, p. 216, discusses comparisons of
alternatives in pairs. The turnover inverse and its uniqueness test are derived here. -/
theorem recover {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (p x : I → ℝ) (r y : J → ℝ)
    (pp : ∀ i, 0 < p i) (rp : ∀ j, 0 < r j)
    (xp : ∀ i, 0 < x i) (yp : ∀ j, 0 < y j) (unit : (∑ i, p i) + (∑ j, r j) = 1)
    (budget : (∑ i, p i / x i) + (∑ j, r j / y j) = 1) :
    let D := fun t : ℝ => (∀ i, 0<x i + t) ∧ ∀ j, 0<y j - t
    let G := fun t : ℝ => (∑ j, r j / (y j * (y j - t))) - (∑ i, p i / (x i * (x i + t)))
    let fits := fun (X : I → ℝ) (Y : J → ℝ) => (∀ i, 0<X i) ∧ (∀ j, 0<Y j) ∧
      (∑ i, p i / X i) + (∑ j, r j / Y j)=1 ∧
      (∀ i, exitRate (fun j => r j / Y j) Y (X i)=exitRate (fun j => r j / y j) y (x i)) ∧
      ∀ j, exitRate (fun i => p i / X i) X (Y j)=exitRate (fun i => p i / x i) x (y j)
    (∀ (A : I → ℝ) (B : J → ℝ), ((∑ i, A i * x i) + (∑ j, B j * y j)=1 ∧
        ∀ i j, p i * (B j * y j) / (x i + y j)=r j * (A i * x i) / (y j + x i)) ↔
      A=(fun i => p i / x i) ∧ B=(fun j => r j / y j)) ∧
      ∃ t, D t ∧ G t=0 ∧ (∀ u, D u → G u=0 → u=t) ∧
        (t=0 ↔ (∑ i, p i / (x i) ^ 2)=∑ j, r j / (y j) ^ 2) ∧ ∀ X Y, fits X Y ↔
          (X=x ∧ Y=y) ∨ (X=(fun i => x i + t) ∧ Y=(fun j => y j - t)) := by
  classical
  intro D G fits
  have zero : D 0 := ⟨fun i => by simpa using xp i, fun j => by simpa using yp j⟩
  have bal : mass p x 0 + mass r y 0=1 := by simpa [mass] using budget
  have id t (ht : D t) : mass p x t + mass r y (-t) - 1=t * G t := by
    have first := massChange p x xp t ht.1
    have other := massChange r y yp (-t) (fun j => by simpa [sub_eq_add_neg] using ht.2 j)
    change _=t * (rate r y (-t) - rate p x t); linarith only [first, other, bal]
  have incr s t (st : s<t) (hs : D s) (ht : D t) : G s<G t := by
    have f := slope p x pp xp st hs.1
    have g := slope r y rp yp (neg_lt_neg st) (fun j => by simpa [sub_eq_add_neg] using ht.2 j)
    change rate r y (-s) - rate p x s<rate r y (-t) - rate p x t; linarith only [f, g]
  obtain ⟨l, ln, lp, bigL⟩ := bracket p x pp xp
  obtain ⟨d, dn, dp, bigR⟩ := bracket r y rp yp
  have box t (it : t ∈ Set.Icc l (-d)) : D t := by
    refine ⟨fun i => by linarith only [lp i, it.1], fun j => by linarith only [dp j, it.2]⟩
  have lr : l≤-d := by linarith
  have dl := box l ⟨le_rfl, lr⟩; have dr := box (-d) ⟨lr, le_rfl⟩
  have gL : G l≤0 := by
    have nn : 0≤mass r y (-l) :=
      sum_nonneg fun j _ => div_nonneg (rp j).le (by linarith only [dl.2 j])
    by_contra! pos; nlinarith only [id l dl, bigL, nn, mul_neg_of_neg_of_pos ln pos]
  have gR : 0≤G (-d) := by
    have nn : 0≤mass p x (-d) := sum_nonneg fun i _ => div_nonneg (pp i).le (dr.1 i).le
    have h := id (-d) dr; rw [neg_neg] at h
    by_contra! neg; nlinarith only [h, bigR, nn, mul_neg_of_pos_of_neg (neg_pos.mpr dn) neg]
  have cont : ContinuousOn G (Set.Icc l (-d)) := by
    dsimp [G]; apply ContinuousOn.sub <;> apply continuousOn_finsetSum <;> intro k _
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      exact fun t it => (mul_pos (yp k) ((box t it).2 k)).ne'
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      exact fun t it => (mul_pos (xp k) ((box t it).1 k)).ne'
  obtain ⟨t, it, root⟩ := intermediate_value_Icc lr cont (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨gL, gR⟩)
  have dt := box t it
  have only u (du : D u) (ru : G u=0) : u=t := by
    rcases lt_trichotomy u t with lt|eq|gt
    · exact False.elim (by have g := incr _ _ lt du dt; linarith only [g, ru, root])
    · exact eq
    · exact False.elim (by have g := incr _ _ gt dt du; linarith only [g, ru, root])
  constructor
  · intro A B; constructor
    · rintro ⟨norm, edge⟩
      have flux i j : p i * (B j * y j)=r j * (A i * x i) := by
        have h := edge i j; rw [add_comm (y j)] at h
        exact (div_left_inj₀ (add_pos (xp i) (yp j)).ne').1 h
      let j₀ : J := Classical.choice inferInstance; let k := B j₀ * y j₀ / r j₀
      have hr : k * r j₀=B j₀ * y j₀ := div_mul_cancel₀ _ (rp j₀).ne'
      have ax i : A i * x i=k * p i := by
        apply mul_right_cancel₀ (rp j₀).ne'
        nlinarith only [flux i j₀, congrArg (fun w : ℝ => p i * w) hr]
      let i₀ : I := Classical.choice inferInstance
      have byj j : B j * y j=k * r j := by
        apply mul_left_cancel₀ (pp i₀).ne'; have h := flux i₀ j
        rw [ax] at h; nlinarith only [h]
      simp_rw [ax, byj] at norm; rw [← mul_sum,← mul_sum,← mul_add, unit, mul_one] at norm
      exact ⟨funext fun i => (eq_div_iff (xp i).ne').2 (by simpa [norm] using ax i),
        funext fun j => (eq_div_iff (yp j).ne').2 (by simpa [norm] using byj j)⟩
    · rintro ⟨rfl, rfl⟩; constructor
      · simpa only [div_mul_cancel₀ _ (xp _).ne', div_mul_cancel₀ _ (yp _).ne'] using unit
      · intro i j; rw [div_mul_cancel₀ _ (yp j).ne', div_mul_cancel₀ _ (xp i).ne',
          add_comm (y j), mul_comm (p i)]
  · refine ⟨t, dt, root, only, ?_, ?_⟩
    · have eq0 : G 0=0 ↔ (∑ i, p i / (x i) ^ 2)=∑ j, r j / (y j) ^ 2 := by
        dsimp [G]; simp only [add_zero, sub_zero,← pow_two]
        constructor <;> intro h <;> linarith only [h]
      constructor
      · rintro rfl; exact eq0.mp root
      · intro h; exact (only 0 zero (eq0.mpr h)).symm
    · intro X Y; constructor
      · rintro ⟨Xp, Yp, B, le, re⟩
        have row i := le i; simp_rw [readout r Y Yp, readout r y yp] at row
        have col j := re j; simp_rw [readout p X Xp, readout p x xp] at col
        obtain ⟨u, L, R⟩ := shifts p x X r y Y pp rp xp yp Xp Yp
          (fun i => (row i).symm) (fun j => (col j).symm)
        have du : D u := ⟨fun i => by rw [← L]; exact Xp _, fun j => by rw [← R]; exact Yp _⟩
        have amt : mass p x u + mass r y (-u)=1 := by
          simpa only [mass, L, R, sub_eq_add_neg] using B
        have prod := id u du; rw [amt, sub_self] at prod; rcases mul_eq_zero.mp prod.symm with z|g
        · subst u; refine Or.inl ⟨funext ?_, funext ?_⟩
          · intro i; simpa using L i
          · intro j; simpa using R j
        · rw [only u du g] at L R; exact Or.inr ⟨funext L, funext R⟩
      · have good u (du : D u) (cost : mass p x u + mass r y (-u)=1) :
            fits (fun i => x i + u) (fun j => y j - u) := by
          refine ⟨du.1, du.2, by simpa [mass, sub_eq_add_neg] using cost, ?_, ?_⟩
          · intro i; rw [readout _ _ du.2, readout _ _ yp]; apply sum_congr rfl; intro j _
            change r j / (x i + u + (y j - u))=r j / (x i + y j); ring_nf
          · intro j; rw [readout _ _ du.1, readout _ _ xp]; apply sum_congr rfl; intro i _
            change p i / (y j - u + (x i + u))=p i / (y j + x i); ring_nf
        rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩)
        · simpa only [add_zero, sub_zero] using good 0 zero (by simpa using bal)
        · apply good t dt; have h := id t dt; rw [root, mul_zero] at h; linarith only [h]

end MathlibExt.GameTheory.CrossRosterExitInverse
