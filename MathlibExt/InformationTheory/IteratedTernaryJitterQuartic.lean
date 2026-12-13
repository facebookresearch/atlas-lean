/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Iterated key jitter on polynomial words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes a polynomial by evaluations. The independent
ternary perturbations of real evaluation addresses are introduced here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.IteratedTernaryJitterQuartic

private noncomputable def mom (l h u v : ℝ) (k : ℕ) := u * (-l)^k + v*h^k

/-- **Coefficient word after one random displacement of a quartic's evaluation key.**
List the five real coefficients in increasing degree. The key moves left by
$l$ with probability $u$, right by $h$ with probability $v$, and otherwise
stays fixed. The affine average of translates has the coefficients below;
its second application corresponds to a fresh displacement, not a reused one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates a polynomial to form code symbols. Here the key
is shifted randomly before its symbol is averaged. -/
noncomputable def blur (p : Fin 5 → ℝ) (l h u v : ℝ) : Fin 5 → ℝ :=
  let M := fun k ↦ u*(-l)^k + v*h^k
  ![p 0+p 1*M 1+p 2*M 2+p 3*M 3+p 4*M 4,
    p 1+2*p 2*M 1+3*p 3*M 2+4*p 4*M 3,
    p 2+3*p 3*M 1+6*p 4*M 2, p 3+4*p 4*M 1, p 4]

private theorem readMoments (s : Fin 5 → ℝ) (l h u v L H U V : ℝ) (live : s 4 ≠ 0)
    (eq : blur s l h u v = blur s L H U V) :
    ∀ k ∈ [1,2,3,4],mom l h u v k=mom L H U V k := by
  have e3 := congrFun eq 3; have e2 := congrFun eq 2
  have e1 := congrFun eq 1; have e0 := congrFun eq 0
  let m := mom l h u v; let M := mom L H U V
  change s 3+4*s 4*m 1=s 3+4*s 4*M 1 at e3
  change s 2+3*s 3*m 1+6*s 4*m 2=s 2+3*s 3*M 1+6*s 4*M 2 at e2
  change s 1+2*s 2*m 1+3*s 3*m 2+4*s 4*m 3=s 1+2*s 2*M 1+3*s 3*M 2+4*s 4*M 3 at e1
  change s 0+s 1*m 1+s 2*m 2+s 3*m 3+s 4*m 4=s 0+s 1*M 1+s 2*M 2+s 3*M 3+s 4*M 4 at e0
  have a : m 1=M 1 := by apply mul_left_cancel₀ live; linear_combination e3/4
  rw [a] at e2 e1 e0
  have b : m 2=M 2 := by apply mul_left_cancel₀ live; linear_combination e2/6
  rw [b] at e1 e0
  have c : m 3=M 3 := by apply mul_left_cancel₀ live; linear_combination e1/4
  rw [c] at e0
  have d : m 4=M 4 := by apply mul_left_cancel₀ live; linear_combination e0
  intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> assumption

/-- **Two successive blurred words identify both sides of a three-point jitter law.**
The unobserved real reference word has degree four, and its rival has degree
at most four. In both models both jump distances and both jump probabilities
are positive, with the probabilities summing to at most one. Observing the
once- and twice-blurred coefficient words identifies the two distances, the
two probabilities and the original word. For any word of degree at most three,
two distinct explicit laws with asymmetric jumps and positive holding mass
give the same first and second words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents messages by polynomial evaluations. Recovering
a hidden ternary key law from successive averaged words is the inverse considered here. -/
theorem recover (p q : Fin 5 → ℝ) (l h u v L H U V : ℝ) (degree : p 4 ≠ 0)
    (left : 0 < l ∧ 0 < L) (right : 0 < h ∧ 0 < H)
    (masses : 0 < u ∧ 0 < v ∧ u + v ≤ 1 ∧ 0 < U ∧ 0 < V ∧ U + V ≤ 1) :
    let run := fun p l h u v ↦ (blur p l h u v,blur (blur p l h u v) l h u v)
    (run p l h u v=run q L H U V ↔ l=L ∧ h=H ∧ u=U ∧ v=V ∧ p=q) ∧
      ∀ f : Fin 5 → ℝ, f 4=0 → run f 1 2 (1/3) (1/6)=run f 2 3 (1/10) (1/15) := by
  intro run; constructor
  · constructor
    · intro obs; have first := congrArg Prod.fst obs; have sec := congrArg Prod.snd obs
      change blur p l h u v=blur q L H U V at first
      change blur (blur p l h u v) l h u v=blur (blur q L H U V) L H U V at sec
      rw [←first] at sec
      have m := readMoments (blur p l h u v) l h u v L H U V (show blur p l h u v 4 ≠ 0 from
          degree) sec
      have e1 := m 1 (by decide); have e2 := m 2 (by decide)
      have e3 := m 3 (by decide); have e4 := m 4 (by decide)
      dsimp only [mom] at e1 e2 e3 e4
      let P := fun z : ℝ ↦ (z+L)*(z-H)
      have f : u*(-l)*P (-l)+v*h*P h=0 := by
        dsimp [P]; linear_combination e3+(L-H)*e2-L*H*e1
      have g : u*(-l)^2*P (-l)+v*h^2*P h=0 := by
        dsimp [P]; linear_combination e4+(L-H)*e3-L*H*e2
      have a : P (-l)=0 := by
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero masses.1.ne' left.1.ne')
          (add_pos left.1 right.1).ne'); linear_combination g-h*f
      have b : P h=0 := by
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero masses.2.1.ne' right.1.ne')
          (add_pos left.1 right.1).ne'); linear_combination g+l*f
      dsimp only [P] at a b
      have ll : l=L := by rcases mul_eq_zero.mp a with z|z <;> linarith only [z,left.1,right.2]
      have hh : h=H := by rcases mul_eq_zero.mp b with z|z <;> linarith only [z,left.2,right.1]
      subst L; subst H
      have uu : u=U := by
        apply mul_left_cancel₀ (mul_ne_zero left.1.ne' (add_pos left.1 right.1).ne')
        linear_combination e2-h*e1
      subst U
      have vv : v=V := by apply mul_left_cancel₀ right.1.ne'; linear_combination e1
      subst V; refine ⟨rfl,rfl,rfl,rfl,?_⟩
      have t4 : p 4=q 4 := congrFun first 4
      have t3 : p 3=q 3 := by simpa [blur,t4] using congrFun first 3
      have t2 : p 2=q 2 := by simpa [blur,t4,t3] using congrFun first 2
      have t1 : p 1=q 1 := by simpa [blur,t4,t3,t2] using congrFun first 1
      have t0 : p 0=q 0 := by simpa [blur,t4,t3,t2,t1] using congrFun first 0
      funext i; fin_cases i <;> assumption
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩; rfl
  · have sameCubic (f : Fin 5 → ℝ) (e : f 4=0) :
        blur f 1 2 (1/3) (1/6)=blur f 2 3 (1/10) (1/15) := by
      funext i; fin_cases i <;> norm_num [blur,e]
    intro f e; have eq := sameCubic f e; apply Prod.ext eq
    dsimp only [run,Prod.snd]; rw [←eq]; exact sameCubic _ e

end MathlibExt.InformationTheory.IteratedTernaryJitterQuartic
