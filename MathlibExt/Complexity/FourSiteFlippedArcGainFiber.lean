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

private theorem twoOpposites (p q x y X Y : ℝ) (pp : p ∈ Ioo (0 : ℝ) 1) (pq : q ∈ Ioo (0 : ℝ) 1)
    (px : 0 < x) (py : 0 < y)
    (u : p * x = q * X) (v : p * y = q * Y)
    (f : (2 * p - 1) * x * y = (2 * q - 1) * X * Y) : p=q := by
  have z : p^2*(x*y)=q^2*(X*Y) := by linear_combination (p*y)*u+(q*X)*v
  have id : (2*p-1)*q^2=(2*q-1)*p^2 := by
    apply mul_right_cancel₀ (mul_pos px py).ne'; linear_combination q^2*f-(2*q-1)*z
  have factor : (p-q)*(p*(1-q)+q*(1-p))=0 := by linear_combination id
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right
    (add_pos (mul_pos pp.1 (sub_pos.mpr pq.2)) (mul_pos pq.1 (sub_pos.mpr pp.2))).ne')

/-- **The full parity of a randomly flipped four-site arc uncovers balanced length mixtures.**
On a four-site ring flip the signs in a uniform cyclic translate of a block of length one,
two or three. The middle length has probability $m$ strictly between zero and one; write
$d$ for half the probability of length one minus half the probability of length three.
Allow unequal unknown positive multiplicative gains at the four sites; gains multiply
when a parity uses multiple sites. Read the four singleton means, the two opposite-pair
means, one triple omitting site three and the full parity. Every adjacent-pair mean is zero.
These identify all three length probabilities. For $d\ne0$ they identify every gain; for
$d=0$ exactly the two opposite gain products remain identifiable, not their factors.
The full parity can be dropped off balance. At balance, dropping it identifies only each
opposite gain product times $m$.
The regression uses actual blocks and positive gains at two distinct middle-length weights.
The algebraic comparison need not impose the probability bound $2|d|\le1-m$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, gives parity response to noise. The four-site
arc-length identification and opposite gain freedom are derived here. -/
theorem four_site_flipped_arc_gain_fiber (m M d D : ℝ) (g G : Fin 4 → ℝ)
    (pm : m ∈ Ioo (0 : ℝ) 1) (pM : M ∈ Ioo (0 : ℝ) 1) (pos : ∀ i, 0 < g i ∧ 0 < G i) :
    let x := fun h : Fin 4 → ℝ => h 0*h 2; let y := fun h : Fin 4 → ℝ => h 1*h 3
    let low := fun m d (h : Fin 4 → ℝ) => (fun i => d*h i,-m*x h,-m*y h,-d*x h*h 1)
    let full := fun m (h : Fin 4 → ℝ) => (2*m-1)*x h*y h
    (low m d g=low M D G ∧ full m g=full M G ↔
      m=M ∧ d=D ∧ ((d≠0 ∧ g=G) ∨ (d=0 ∧ x g=x G ∧ y g=y G))) ∧
      (d≠0 → (low m d g=low M D G ↔ m=M ∧ d=D ∧ g=G)) ∧
      (d=0 → (low m d g=low M D G ↔ D=0 ∧ m*x g=M*x G ∧ m*y g=M*y G)) := by
  intro x y low full
  have px h (p : ∀ i : Fin 4,0<h i) : 0<x h := mul_pos (p 0) (p 2)
  have py h (p : ∀ i : Fin 4,0<h i) : 0<y h := mul_pos (p 1) (p 3)
  have zero (d D : ℝ) (s : ∀ i,d*g i=D*G i) : d=0 ↔ D=0 := by
    constructor
    · intro e; have z := s 0; rw [e,zero_mul,eq_comm,mul_eq_zero] at z
      exact z.resolve_right (pos 0).2.ne'
    · intro e; have z := s 0; rw [e,zero_mul,mul_eq_zero] at z
      exact z.resolve_right (pos 0).1.ne'
  have normal m d h M D H : low m d h=low M D H ↔
      (∀ i,d*h i=D*H i) ∧ m*x h=M*x H ∧ m*y h=M*y H ∧ d*x h*h 1=D*x H*H 1 := by
    dsimp only [low]; simp only [Prod.mk.injEq,funext_iff,neg_mul,neg_inj]
  have all : (low m d g=low M D G ∧ full m g=full M G) ↔
      m=M ∧ d=D ∧ ((d≠0 ∧ g=G) ∨ (d=0 ∧ x g=x G ∧ y g=y G)) := by
    constructor
    · rintro ⟨l,f⟩; obtain ⟨s,a,b,c⟩ := (normal ..).mp l
      have mm := twoOpposites m M _ _ _ _ pm pM (px g (fun i => (pos i).1))
        (py g (fun i => (pos i).1)) a b f
      subst M; have xx := mul_left_cancel₀ pm.1.ne' a; have yy := mul_left_cancel₀ pm.1.ne' b
      by_cases z : d=0
      · exact ⟨rfl,z.trans ((zero d D s).mp z).symm,Or.inr ⟨z,xx,yy⟩⟩
      · have p := s 0; have q := s 2
        have squares : d^2=D^2 := by
          apply mul_right_cancel₀ (px g (fun i => (pos i).1)).ne'
          change g 0*g 2=G 0*G 2 at xx; dsimp only [x]
          linear_combination (d*g 2)*p+(D*G 0)*q-D^2*xx
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with eq|eq
        · subst D; exact ⟨rfl,rfl,Or.inl ⟨z,funext fun i => mul_left_cancel₀ z (s i)⟩⟩
        · rw [eq] at p; have t : D*(g 0+G 0)=0 := by linear_combination -p
          have bad := (mul_eq_zero.mp t).resolve_right (add_pos (pos 0).1 (pos 0).2).ne'
          exact (z (by rw [eq,bad,neg_zero])).elim
    · rintro ⟨rfl,rfl,⟨_,rfl⟩|⟨rfl,e,f⟩⟩
      · exact ⟨rfl,rfl⟩
      · constructor
        · apply (normal ..).mpr; simp [e,f]
        · dsimp only [full]; rw [e,f]
  refine ⟨all,?_,?_⟩
  · intro nz; constructor
    · intro obs; obtain ⟨si,a,b,t⟩ := (normal ..).mp obs
      have one := si 1
      have xx : x g=x G := by
        apply mul_left_cancel₀ (mul_ne_zero nz (pos 1).1.ne')
        linear_combination t-x G*one
      rw [←xx] at a; have eq := mul_right_cancel₀ (px g (fun i => (pos i).1)).ne' a
      rw [←eq] at b; have yy := mul_left_cancel₀ pm.1.ne' b
      have f : full m g=full M G := by dsimp only [full]; rw [eq,xx,yy]
      obtain ⟨mm,dd,pair|pair⟩ := all.mp ⟨obs,f⟩
      · exact ⟨mm,dd,pair.2⟩
      · exact (nz pair.1).elim
    · rintro ⟨rfl,rfl,rfl⟩; rfl
  · rintro rfl; rw [normal]; constructor
    · rintro ⟨s,a,b,_⟩; exact ⟨(zero 0 D s).mp rfl,a,b⟩
    · rintro ⟨rfl,a,b⟩; exact ⟨fun i => by ring,a,b,by ring⟩

end MathlibExt.Probability
