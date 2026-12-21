/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The best pair seeding for a majority score switches while one-swap comparisons stay put.**
Take the values $v=(z,-3,-2,0,1,3)$, where $-10<z<-3$, and partition the six indices into
three pairs. For the $j$-th pair $\{a,b\}$ put $d_j=(v_a+v_b)/20$, and score the pairing by
$(d_0+d_1+d_2-d_0d_1d_2)/2$. Among all fifteen pairings, the unique maximizer of this score
is $(01,25,34)$ for $z>-5$ and $(05,14,23)$ for $z<-5$. Only these two maximize at $z=-5$.
Yet the strict ordering of *any* two pairings sharing one pair is the same as at $z=-6$ for
the entire open range, including equality by comparison in both directions. Pairs use
zero-based indices.

Read probabilistically, six independent sign voters have means $v/10$, each pair sends its
common vote if unanimous and a fresh fair coin on a tie, and the majority of the three
delegates is the final vote; the score is then the mean of that final vote. The theorem
proves the statements about the defined score, not this model. The regression counts final
verdicts under independent tie coins on each side of the switch, without connecting the
count to the score.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, defines a finite product sampling space. The
delegate seeding switch and local comparison pattern are derived here. -/
theorem pair_delegate_seeding_switch (z : ℝ) (hz : z ∈ Ioo (-10 : ℝ) (-3)) :
    let M : Fin 15 → Fin 3 → Fin 6 × Fin 6 := ![![(0,1),(2,3),(4,5)],
      ![(0,1),(2,4),(3,5)],
      ![(0,1),(2,5),(3,4)],
      ![(0,2),(1,3),(4,5)],
      ![(0,2),(1,4),(3,5)],
      ![(0,2),(1,5),(3,4)],
      ![(0,3),(1,2),(4,5)],
      ![(0,3),(1,4),(2,5)],
      ![(0,3),(1,5),(2,4)],
      ![(0,4),(1,2),(3,5)],
      ![(0,4),(1,3),(2,5)],
      ![(0,4),(1,5),(2,3)],
      ![(0,5),(1,2),(3,4)],
      ![(0,5),(1,3),(2,4)],
      ![(0,5),(1,4),(2,3)]]
    let near := fun i j => i≠j ∧ ∃ a b : Fin 3,M i a=M j b
    let score := fun (t : ℝ) (i : Fin 15) =>
      let v : Fin 6 → ℝ := ![t,-3,-2,0,1,3]
      let d := fun j => (v (M i j).1+v (M i j).2)/20
      (d 0+d 1+d 2-d 0*d 1*d 2)/2
    (∀ i j,near i j → (score z i<score z j ↔ score (-6) i<score (-6) j)) ∧
      ∀ i,(∀ j,score z j≤score z i) ↔ (i=2 ∧ -5≤z) ∨ (i=14 ∧ z≤ -5) := by
  intro M near score
  let K : Fin 15 → ℤ × ℤ := ![(-8,24),(-3,9),(1,-3),(-12,24),(-6,12),
      (0,0),(-20,0),(-2,0),(0,0),(-15,-15),
      (-3,-3),(0,0),(-5,-15),(3,9),(4,12)]
  let line := fun (t : ℝ) i => ((K i).1:ℝ)*t+(K i).2
  let ii := fun (t : ℤ) i => (K i).1*t+(K i).2
  have algebra (t : ℝ) (i : Fin 15) : 16000*score t i=400*(t-1)-line t i := by
    fin_cases i <;> norm_num [score,M,line,K] <;> ring
  have order (t : ℝ) i j : score t i<score t j ↔ line t j<line t i := by
    constructor <;> intro u <;> linarith only [algebra t i,algebra t j,u]
  have cert i j (h : near i j) :
      (ii (-6) i < ii (-6) j → ii (-10) i ≤ ii (-10) j ∧ ii (-3) i ≤ ii (-3) j) ∧
      (ii (-6) i=ii (-6) j → K i=K j) := by
    revert h; revert j; fin_cases i <;> decide
  have pos (a b : ℝ) (l : 0≤a*(-10)+b) (r : 0≤a*(-3)+b) (mid : 0<a*(-6)+b) : 0<a*z+b := by
    rcases lt_trichotomy a 0 with n|n|n
    · nlinarith only [r,mul_pos (neg_pos.mpr n) (sub_pos.mpr hz.2)]
    · rw [n] at mid ⊢; linarith only [mid]
    · nlinarith only [l,mul_pos n (sub_pos.mpr hz.1)]
  have fixed i j (h : near i j) (e : ii (-6) i < ii (-6) j) : line z i<line z j := by
    obtain ⟨L,R⟩ := (cert i j h).1 e
    have p10 i : line (-10) i=(ii (-10) i:ℝ) := by simp [ii,line]
    have p3 i : line (-3) i=(ii (-3) i:ℝ) := by simp [ii,line]
    have p6 i : line (-6) i=(ii (-6) i:ℝ) := by simp [ii,line]
    have l : line (-10) i≤line (-10) j := by rw [p10,p10]; exact_mod_cast L
    have r : line (-3) i≤line (-3) j := by rw [p3,p3]; exact_mod_cast R
    have m : line (-6) i<line (-6) j := by rw [p6,p6]; exact_mod_cast e
    dsimp only [line] at l r m ⊢
    have p := pos ((K j).1-(K i).1) ((K j).2-(K i).2)
    nlinarith only [p (by linarith only [l]) (by linarith only [r]) (by linarith only [m])]
  constructor
  · intro i j h; rw [order,order]; have rev : near j i := by
      obtain ⟨ne,a,b,e⟩ := h; exact ⟨ne.symm,b,a,e.symm⟩
    have z6 i : line (-6) i=(ii (-6) i:ℝ) := by simp [ii,line]
    rw [z6,z6]; rcases lt_trichotomy (ii (-6) j) (ii (-6) i) with l|e|r
    · exact iff_of_true (fixed j i rev l) (by exact_mod_cast l)
    · have k := (cert j i rev).2 e; simp only [line,k,e,lt_self_iff_false]
    · exact iff_of_false (fixed i j h r).not_gt (by exact_mod_cast r.not_gt)
  · intro i; have le j : score z j≤score z i ↔ line z i≤line z j := by
      rw [←not_lt,←not_lt,order]
    have left (h : -5≤z) j : line z 2≤line z j := by
      fin_cases j <;> norm_num [line,K] <;> linarith only [h,hz.1,hz.2]
    have right (h : z≤ -5) j : line z 14≤line z j := by
      fin_cases j <;> norm_num [line,K] <;> linarith only [h,hz.1,hz.2]
    constructor
    · intro best; have L := (le 2).mp (best 2); have R := (le 14).mp (best 14)
      fin_cases i <;> norm_num [line,K] at L R ⊢ <;> linarith only [L,R,hz.1,hz.2]
    · rintro (⟨rfl,h⟩|⟨rfl,h⟩) j
      · exact (le j).mpr (left h j)
      · exact (le j).mpr (right h j)

end MathlibExt.Probability
