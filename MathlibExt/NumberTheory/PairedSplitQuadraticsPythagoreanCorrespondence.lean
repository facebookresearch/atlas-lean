/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous splitting of a pair of quadratics and Pythagorean triples -/

namespace MetaMathlibExt
open Polynomial

private abbrev split (m n : ℤ) := ∃ u v : ℤ,
  X^2 + C m*X+C n = (X+C u)*(X+C v)
private abbrev triples := {t : ℤ × ℤ × ℤ // 0<t.1 ∧ t.1<t.2.1 ∧ t.2.1<t.2.2 ∧
  t.1^2+t.2.1^2=t.2.2^2}
private abbrev pairs := {s : ℤ × ℤ // 0<s.1 ∧ 0<s.2 ∧ split s.1 s.2 ∧ split s.1 (-s.2)}

private lemma coeffs (m n : ℤ) : split m n ↔ ∃ u v : ℤ, u+v=m ∧ u*v=n := by
  constructor
  · rintro ⟨u,v,H⟩; have A := congrArg (Polynomial.eval 0) H
    have B := congrArg (Polynomial.eval 1) H
    simp at A B; exact ⟨u,v,by nlinarith,A.symm⟩
  · rintro ⟨u,v,rfl,rfl⟩; exact ⟨u,v,by rw [map_add,map_mul]; ring⟩

private lemma evenproduct {a b c : ℤ} (E : a ^ 2 + b ^ 2 = c ^ 2) : a*b=2*(a*b/2) := by
  have small (x : ℤ) : x^2%4 = if x%2=0 then 0 else 1 := by
    rw [sq,Int.mul_emod]; have H : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
    rcases H with H|H|H|H <;> rw [H] <;> split_ifs <;> omega
  have F := congrArg (· % (4:ℤ)) E; rw [Int.add_emod,small,small,small] at F
  have G : a%2=0 ∨ b%2=0 := by split_ifs at F <;> omega
  have H := Int.mul_emod a b 2; rcases G with J|J <;> rw [J] at H <;> simp at H <;> omega

private lemma ofdisc {m n d : ℤ} (E : m ^ 2 - 4 * n = d ^ 2) : split m n := by
  have H := congrArg (· % (2:ℤ)) E
  have dm : d%2=m%2 := by rw [Int.sq_emod_two] at H; rw [← Int.sq_emod_two m]; omega
  have L : 2*((m-d)/2)=m-d := by omega
  have U : 2*((m+d)/2)=m+d := by omega
  apply (coeffs ..).mpr
  refine ⟨(m-d)/2,(m+d)/2,by omega,?_⟩
  nlinarith [show (2*((m-d)/2))*(2*((m+d)/2))=(m-d)*(m+d) by rw [L,U]]

private def fw (t : triples) : pairs := by
  obtain ⟨⟨a,b,c⟩,A,B,C,E⟩ := t
  change 0<a at A; change a<b at B; change b<c at C; change a^2+b^2=c^2 at E
  have H := evenproduct E
  exact ⟨(c,a*b/2),by omega,by have := mul_pos A (lt_trans A B); omega,
    ofdisc (d:=b-a) (by nlinarith),ofdisc (d:=a+b) (by nlinarith)⟩

private lemma inject : Function.Injective fw := by
  rintro ⟨⟨a,b,c⟩,A,B,C,E⟩ ⟨⟨f,g,h⟩,F,G,H,I⟩ K
  have m := congrArg (fun s : pairs ↦ s.val.1) K; change c=h at m; subst h
  have n := congrArg (fun s : pairs ↦ s.val.2) K; change a*b/2=f*g/2 at n
  dsimp only at A B C E F G H I
  have u := evenproduct E; have v := evenproduct I; have eq : a*b=f*g := by omega
  have sum : a+b=f+g := (sq_eq_sq₀ (by omega) (by omega)).mp (by nlinarith)
  have diff : b-a=g-f := (sq_eq_sq₀ (by omega) (by omega)).mp (by nlinarith)
  have A' : a=f := by omega
  have B' : b=g := by omega
  subst f; subst g; rfl

private lemma surj : Function.Surjective fw := by
  rintro ⟨⟨m,n⟩,M,N,P,Q⟩; dsimp only at M N P Q
  obtain ⟨r,s,H,L⟩ := (coeffs ..).mp P; obtain ⟨t,u,J,K⟩ := (coeffs ..).mp Q
  let d := |r-s|; let e := |t-u|
  have d0 : 0≤d := abs_nonneg _; have e0 : 0≤e := abs_nonneg _
  have D : d^2=m^2-4*n := by dsimp [d]; rw [sq_abs,← H]; nlinarith
  have E : e^2=m^2+4*n := by dsimp [e]; rw [sq_abs,← J]; nlinarith
  have dpos : 0<d := by
    by_contra! bad; have Z : d=0 := by omega
    have eq : e^2=2*m^2 := by rw [Z] at D; nlinarith
    apply irrational_sqrt_two.ne_rational e m
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (by exact_mod_cast e0)
      (by exact_mod_cast M.le))).mp
    rw [Real.sq_sqrt (by norm_num),div_pow,eq_div_iff (by positivity)]
    exact_mod_cast eq.symm
  have lt : d<e := (sq_lt_sq₀ d0 e0).mp (by omega)
  have dm : d%2=m%2 := by
    have H := Int.sq_emod_two d; rw [D] at H; have J := Int.sq_emod_two m; omega
  have em : e%2=m%2 := by
    have H := Int.sq_emod_two e; rw [E] at H; have J := Int.sq_emod_two m; omega
  let a := (e-d)/2; let b := (e+d)/2
  have A : 2*a=e-d := by dsimp [a]; omega
  have B : 2*b=e+d := by dsimp [b]; omega
  have norm : a^2+b^2=m^2 := by nlinarith [congrArg (·^(2:ℕ)) A,congrArg (·^(2:ℕ)) B]
  have bpos : 0<b := by omega
  have bm : b<m := (sq_lt_sq₀ bpos.le M.le).mp (by nlinarith [sq_pos_of_pos (show 0<a by omega)])
  have ap : 0<a := by omega
  have ab : a<b := by omega
  refine ⟨⟨(a,b,m),ap,ab,bm,norm⟩,?_⟩
  apply Subtype.ext; change (m,a*b/2)=(m,n); congr 1
  have eq := congrArg₂ (·*·) A B; have F : a*b=2*n := by nlinarith
  omega

private lemma fw_inv (t : triples) {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (Hu : u ^ 2 = (fw t).val.1 ^ 2 - 4 * (fw t).val.2)
    (Hv : v ^ 2 = (fw t).val.1 ^ 2 + 4 * (fw t).val.2) :
    t.val = ((v - u) / 2, (v + u) / 2, (fw t).val.1) := by
  obtain ⟨⟨a, b, c⟩, A, B, C, E⟩ := t
  change u ^ 2 = c ^ 2 - 4 * (a * b / 2) at Hu
  change v ^ 2 = c ^ 2 + 4 * (a * b / 2) at Hv
  dsimp only at A B C E
  change (a, b, c) = ((v - u) / 2, (v + u) / 2, c)
  have H := evenproduct E
  have du : u = b - a := (sq_eq_sq₀ hu (by omega)).mp (by nlinarith)
  have dv : v = a + b := (sq_eq_sq₀ hv (by omega)).mp (by nlinarith)
  subst du; subst dv
  rw [show (a + b - (b - a)) / 2 = a by omega, show (a + b + (b - a)) / 2 = b by omega]

/-- **Ordered Pythagorean triples correspond to pairs of split integer quadratics.**
There is a bijection $e$ from the integer triples $(a,b,c)$ with $0<a<b<c$ and
$a^2+b^2=c^2$ onto the integer pairs $(m,n)$ with $m>0$ and $n>0$ for which both $X^2+mX+n$
and $X^2+mX-n$ split into monic linear factors over the integers. It sends $(a,b,c)$ to
$(c,ab/2)$. Its inverse sends $(m,n)$ to $((v-u)/2,(v+u)/2,m)$, where $u\ge0$ and $v\ge0$
satisfy $u^2=m^2-4n$ and $v^2=m^2+4n$.

Source: K. Conrad, [*Pythagorean triples*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pythagtriple.pdf),
§4, p. 7, displayed one-to-one correspondence and table. -/
public theorem paired_split_quadratics_pythagorean_correspondence :
    ∃ e : {t : ℤ × ℤ × ℤ // 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2} ≃ {s : ℤ × ℤ //
      0 < s.1 ∧ 0 < s.2 ∧
        (∃ u v : ℤ, X ^ 2 + C s.1 * X + C s.2 = (X + C u) * (X + C v)) ∧
        ∃ u v : ℤ, X ^ 2 + C s.1 * X + C (-s.2) = (X + C u) * (X + C v)},
      (∀ t, (e t).val = (t.val.2.2, t.val.1 * t.val.2.1 / 2)) ∧
      ∀ s u v, 0 ≤ u → 0 ≤ v → u ^ 2 = s.val.1 ^ 2 - 4 * s.val.2 →
        v ^ 2 = s.val.1 ^ 2 + 4 * s.val.2 →
          (e.symm s).val = ((v - u) / 2, (v + u) / 2, s.val.1) := by
  let E := Equiv.ofBijective fw ⟨inject,surj⟩
  refine ⟨E,fun _ ↦ rfl,fun s u v hu hv Hu Hv ↦ ?_⟩
  have hs : fw (E.symm s) = s := E.apply_symm_apply s
  have key := fw_inv (E.symm s) hu hv (by rw [hs]; exact Hu) (by rw [hs]; exact Hv)
  rw [hs] at key; exact key

end MetaMathlibExt
