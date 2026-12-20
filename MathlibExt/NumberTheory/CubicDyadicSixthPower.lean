/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The sixth power of the marked dyadic ideal of the cubic of discriminant minus 4027

## References

* J. S. Milne, *Algebraic Number Theory*, Example 5.14.
-/

open Polynomial Ideal Set
open scoped Pointwise NumberField
namespace NumberField

private lemma products {R : Type*} [CommRing R] (a t : R) (n : ℕ) :
    ∀ x ∈ ({a,t} : Set R)^n, ∃ j≤n, x=a^(n-j)*t^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]; rintro x ⟨y,hy,z,hz,rfl⟩
    obtain ⟨j,le,rfl⟩ := ih y hy
    rcases hz with rfl|hz
    · refine ⟨j,by omega,?_⟩; rw [show n+1-j=n-j+1 by omega,pow_succ]; ring
    · obtain rfl : z=t := hz; exact ⟨j+1,by omega,by simp [pow_succ,mul_assoc]⟩

private lemma powerIdeal {R : Type*} [CommRing R] (a : R) (h : a ^ 3 + 10 * a + 1 = 0) :
    (Ideal.span {2,1+a}:Ideal R)^6=Ideal.span {1+3*a} := by
  let P : Ideal R := Ideal.span {2,1+a}; let t := 1+a; let w := 1+3*a
  have repr (n : ℕ) : P^n=Ideal.span (({2,t} : Set R)^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,ih]; exact Ideal.span_mul_span ..
  let v : Fin 7 → R := ![91-3*a+9*a^2,41-a+3*a^2,19+5*a+a^2,9+7*a+3*a^2,
    3-7*a+5*a^2,-1-27*a-a^2,-9*a-14*a^2]
  have div (j : Fin 7) : (2:R)^(6-j.val)*t^j.val=w*v j := by
    fin_cases j <;> dsimp [t,w,v]
    · linear_combination ((-27))*h
    · linear_combination ((-9))*h
    · linear_combination ((-3))*h
    · linear_combination ((-1))*h
    · linear_combination ((1)+(4)*a^1)*h
    · linear_combination ((3)+(10)*a^1+(2)*a^2)*h
    · linear_combination ((1)+(5)*a^1+(6)*a^2+(1)*a^3)*h
  have mem (j : Fin 7) : (2:R)^(6-j.val)*t^j.val∈P^6 := by
    have m := Ideal.mul_mem_mul
      (Ideal.pow_mem_pow (I := P) (show (2:R)∈P from Ideal.subset_span (by simp)) (6-j.val))
      (Ideal.pow_mem_pow (I := P) (show t∈P from Ideal.subset_span (by simp [t])) j.val)
    rwa [←pow_add,Nat.sub_add_cancel (by omega : j.val≤6)] at m
  apply le_antisymm
  · rw [repr,Ideal.span_le]; intro x hx; obtain ⟨j,hj,rfl⟩ := products 2 t 6 x hx
    exact Ideal.mem_span_singleton.mpr ⟨v ⟨j,by omega⟩,div ⟨j,by omega⟩⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    let c : Fin 7 → R := ![-12*a,0,-8,0,0,0,52+5*a^2]
    have good := (P^6).sum_mem (t := Finset.univ)
      (fun (j : Fin 7) _ => (P^6).mul_mem_left (c j) (mem j))
    convert good using 1
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_two]; dsimp [t,c]
    linear_combination ((77) + (-55)*a^1 + (-107)*a^2 + (-77)*a^3 + (-30)*a^4 + (-5)*a^5)*h

private lemma localTest {K : Type*} [Field K] (p : ℕ)
    (v : 𝓞 K →+* ZMod p) {u : 𝓞 K} (h : IsSquare (u : K)) : IsSquare (v u) := by
  obtain ⟨y,hy⟩ := h; have int : IsIntegral ℤ y := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [pow_two,←hy]; exact u.property)
  let b : 𝓞 K := ⟨y,int⟩
  exact ⟨v b,by rw [←map_mul]; exact congrArg v (show u=b*b from Subtype.ext hy)⟩

private lemma dyadicPrime {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (gen : Algebra.adjoin ℤ {a} = ⊤) (minp : minpoly ℤ a = X ^ 3 + 10 * X + 1) :
    let P := Ideal.span ({2,1+a} : Set (𝓞 K))
    P.IsPrime ∧ P.absNorm = 2 := by
  intro P
  have hp : ¬2 ∣ RingOfIntegers.exponent a := by
    rw [RingOfIntegers.exponent_eq_one_iff.mpr gen]; decide
  let f : ℤ[X] := X+1
  have q : f.map (Int.castRingHom (ZMod 2))=X+1 := by simp [f]
  have hit : f.map (Int.castRingHom (ZMod 2)) ∈ RingOfIntegers.monicFactorsMod a 2 := by
    rw [RingOfIntegers.mem_monicFactorsMod_iff,q,minp]
    refine ⟨irreducible_of_degree_eq_one (by compute_degree!),by monicity!,?_⟩
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_ofNat,Polynomial.map_one]
    refine ⟨X^2+X+1,?_⟩; have h : (2:(ZMod 2)[X])=0 := CharP.cast_eq_zero _ 2
    linear_combination (-X^2+4*X)*h
  let Q := (Ideal.primesOverSpanEquivMonicFactorsMod hp).symm ⟨_,hit⟩
  have hQ := Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hp hit
  have eq : Q.val=P := by simpa [Q,P,f,add_comm] using hQ
  have deg := Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp hit
  change Q.val.inertiaDeg ℤ=(f.map _).natDegree at deg; rw [q] at deg
  have one : Q.val.inertiaDeg ℤ=1 := deg.trans (by compute_degree!)
  let := Q.2.1; let := Q.2.2
  let : Infinite (𝓞 K) := Infinite.of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
  have norm := Ideal.natAbs_pow_inertiaDeg (R := 𝓞 K) 2 Q.val
  rw [one,pow_one] at norm
  exact ⟨eq ▸ Q.2.1,eq ▸ norm.symm⟩

/-- **A marked ideal above two has an explicit sixth power and a square obstruction.**
Let $K$ be a number field with a real embedding $\sigma$, let $a$ be an algebraic integer of $K$
with minimal polynomial $X^3+10X+1$ generating the ring of integers, and let
$\mathfrak p=(2,1+a)$. Then $\mathfrak p$ is prime of absolute norm $2$, $\mathfrak p^6=(-1-3a)$,
and $-1-3a=(a-1)^3/(a+2)$ in $K$. For every integer $m$ and sign $\varepsilon$, the element
$\varepsilon a^m(a-1)/(a+2)$ is not a square in $K$. This is not a claim that the ideal generates
the full class group.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Example 5.14, p. 93. The integral polynomial for the sixth-power generator is computed
here. The two finite residues and the sign test are those used in the example. -/
public theorem minus_4027_cubic_dyadic_sixth_power_and_square_obstruction {K : Type*}
    [Field K] [NumberField K] (σ : K →+* ℝ) (a : 𝓞 K) (gen : Algebra.adjoin ℤ {a} = ⊤)
    (minp : minpoly ℤ a = X ^ 3 + 10 * X + 1) :
    let x : K := a
    let P : Ideal (𝓞 K) := Ideal.span {2,1+a}
    P.IsPrime ∧ P.absNorm=2 ∧ P^6=Ideal.span {-1-3*a} ∧ (x-1)^3/(x+2)= -1-3*x ∧
      ∀ m : ℤ, ∀ ε : K, ε=1 ∨ ε= -1 → ¬IsSquare (ε*x^m*((x-1)/(x+2))) := by
  intro x P
  have eq : a ^ 3 + 10 * a + 1 = 0 := by
    have h := minpoly.aeval ℤ a; rw [minp] at h; simpa [map_ofNat] using h
  have e : x^3+10*x+1=0 := by
    change (algebraMap (𝓞 K) K a)^3+10*algebraMap (𝓞 K) K a+1=0
    simpa only [map_add,map_pow,map_mul,map_ofNat,map_one,map_zero] using
      congrArg (algebraMap (𝓞 K) K) eq
  have nz : x≠0 := by intro z; rw [z] at e; norm_num at e
  have den : x+2≠0 := by
    intro z; have hx : x= -2 := by linear_combination z
    rw [hx] at e; norm_num at e
  have negGen : -1-3*a= -(1+3*a) := by ring
  obtain ⟨prime,norm⟩ := dyadicPrime a gen minp
  refine ⟨prime,norm,(powerIdeal a eq).trans (by rw [negGen,Ideal.span_singleton_neg]),
    (div_eq_iff den).mpr (by linear_combination e),?_⟩
  let b := PowerBasis.ofAdjoinEqTop' a.isIntegral gen
  have bg : b.gen=a := by simp [b]
  have red (p : ℕ) (r : ZMod p) (hr : r^3+10*r+1=0) : ∃ v : 𝓞 K →+* ZMod p, v a=r := by
    have h : aeval r (minpoly ℤ b.gen)=0 := by rw [bg,minp]; simpa [map_ofNat] using hr
    exact ⟨(b.lift r h).toRingHom,bg ▸ b.lift_gen r h⟩
  obtain ⟨f,hf⟩ := red 29 2 (by decide +kernel)
  obtain ⟨g,hg⟩ := red 7 4 (by decide +kernel)
  have nr (u : 𝓞 K) (p : ℕ) (v : 𝓞 K →+* ZMod p) (h : ¬IsSquare (v u)) : ¬IsSquare (u : K) :=
    fun sq => h (localTest p v sq)
  intro m ε sign sq
  obtain ⟨y,hy⟩ := sq
  have divsq : IsSquare (ε*x^(m%2)*(x-1)*(x+2)) := by
    refine ⟨y*(x+2)/(x^(m/2)),?_⟩
    have eqm : m=m%2+(m/2)*2 := by omega
    have power : x^m=x^(m%2)*(x^(m/2))^2 := calc
      x^m = x^(m%2+(m/2)*2) := congrArg (fun j : ℤ => x^j) eqm
      _ = _ := by rw [zpow_add₀ nz,zpow_mul]; norm_cast
    rw [power] at hy
    field_simp [nz,den] at hy ⊢; linear_combination hy
  have realEq := congrArg σ e
  simp only [map_add,map_pow,map_mul,map_ofNat,map_one,map_zero] at realEq
  have negx : σ x<0 := by by_contra! h; nlinarith [pow_nonneg h 3]
  have gt : -1<σ x := by
    by_contra! h; have z : σ x≤0 := negx.le
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (σ x)) z]
  rcases (show m%2=0 ∨ m%2=1 by omega) with he|he <;> rw [he] at divsq
  · rw [zpow_zero,mul_one] at divsq; rcases sign with rfl|rfl
    · obtain ⟨y,hy⟩ := divsq; have h := congrArg σ hy
      simp only [map_mul,map_sub,map_add,map_one,map_ofNat,one_mul] at h; nlinarith
    · apply nr (-(a-1)*(a+2)) 7 g (by
        simp only [map_mul,map_neg,map_add,map_sub,map_one,map_ofNat,hg]; decide +kernel)
      simpa [x,map_ofNat] using divsq
  · rw [zpow_one] at divsq; rcases sign with rfl|rfl
    · apply nr (a*(a-1)*(a+2)) 29 f (by
        simp only [map_mul,map_add,map_sub,map_one,map_ofNat,hf]; decide +kernel)
      simpa [x,map_ofNat] using divsq
    · apply nr (-a*(a-1)*(a+2)) 29 f (by
        simp only [map_mul,map_neg,map_add,map_sub,map_one,map_ofNat,hf]; decide +kernel)
      simpa [x,map_ofNat] using divsq

end NumberField
