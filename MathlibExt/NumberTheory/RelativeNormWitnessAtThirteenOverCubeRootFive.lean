/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Residue labels of split primes in a pure cubic normal closure -/

namespace MetaMathlibExt
open NumberField Ideal Module Matrix
open scoped NumberField BigOperators
private lemma makeMap {R : Type*} [CommRing R] {n p : ℕ} (e : Basis (Fin n) ℤ R)
    (c : Fin n → Fin n → Fin n → ℤ) (C : ∀ i j, e i * e j = ∑ k, c i j k • e k)
    (a : Fin n) (E : e a = 1) (t : Fin n → ZMod p) (T : t a = 1)
    (v : ∀ i j, t i * t j = ∑ k, c i j k • t k) : ∃ f : R →+* ZMod p, ∀ i, f (e i)=t i := by
  let h := e.constr ℤ t
  have M (i j : Fin n) : h (e i*e j)=h (e i)*h (e j) := by
    rw [C]; simp only [h,map_sum,map_smul,Basis.constr_basis,v]
  let f : R →+* ZMod p := {
    toFun := h
    map_zero' := h.map_zero
    map_add' := h.map_add
    map_one' := E ▸ (e.constr_basis ℤ t a).trans T
    map_mul' := fun x y ↦ by
      conv_lhs => rw [← e.sum_repr x,← e.sum_repr y]
      conv_rhs => rw [← e.sum_repr x,← e.sum_repr y]
      simp only [map_sum,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_smul,M] }
  exact ⟨f,e.constr_basis ℤ t⟩
private lemma kernelLabels {R : Type*} [CommRing R] {p : ℕ}
    (f g : R →+* ZMod p) (eq : RingHom.ker f = RingHom.ker g) (z : R) : f z=g z := by
  obtain ⟨c,H⟩ := ZMod.intCast_surjective (f z)
  have M : z-(c:R)∈RingHom.ker f := by change f _=0; rw [map_sub,map_intCast,H,sub_self]
  rw [eq] at M; change g _=0 at M; rw [map_sub,map_intCast,sub_eq_zero,H] at M; exact M.symm
private lemma normExt {K : Type*} [Field K] [NumberField K] {I J : Ideal (𝓞 K)}
    (le : I ≤ J) (hi : I.absNorm = J.absNorm) (non : J.absNorm ≠ 0) : I=J := by
  obtain ⟨T,Tp⟩ := Ideal.dvd_iff_le.mpr le; rw [Tp,map_mul] at hi
  have h : T.absNorm=1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero non)
    (show J.absNorm*T.absNorm=J.absNorm*1 by rwa [mul_one])
  rw [Tp,Ideal.absNorm_eq_one_iff.mp h,mul_top]
private lemma split {K : Type*} [Field K] [NumberField K] {n p : ℕ} [Fact p.Prime]
    (r : finrank ℤ (𝓞 K) = n) (h : Fin n → 𝓞 K →+* ZMod p)
    (inj : Function.Injective fun i ↦ RingHom.ker (h i)) :
    let P (i : Fin n) := RingHom.ker (h i)
    (∀ i, (P i).IsMaximal ∧ (P i).absNorm=p) ∧ (∏ i, P i)=span {(p:𝓞 K)} := by
  let P (i : Fin n) := RingHom.ker (h i)
  have sur (i : Fin n) : Function.Surjective (h i) := by
    intro z; obtain ⟨c,rfl⟩ := ZMod.intCast_surjective z; exact ⟨c,map_intCast ..⟩
  have M (i : Fin n) : (P i).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (sur i)
  have N (i : Fin n) : (P i).absNorm=p := by
    rw [absNorm_apply,Submodule.cardQuot_apply,Nat.card_congr
      (RingHom.quotientKerEquivOfSurjective (sur i)).toEquiv,Nat.card_zmod]
  have D : (∏ i, P i) ∣ span {(p:𝓞 K)} := Fintype.prod_dvd_of_coprime (fun i j ne ↦
    isCoprime_iff_sup_eq.mpr ((M i).coprime_of_ne (M j) (inj.ne ne))) fun i ↦ by
      apply dvd_iff_le.mpr; rw [span_singleton_le_iff_mem]; change h i (p:𝓞 K)=0
      rw [map_natCast,ZMod.natCast_self]
  have eq := normExt (dvd_iff_le.mp D) (by rw [absNorm_span_natCast,r,map_prod]; simp [N])
    (by rw [map_prod]; simp [N,(Fact.out : p.Prime).ne_zero])
  exact ⟨fun i ↦ ⟨M i,N i⟩,eq.symm⟩

private abbrev beta {R : Type*} [Ring R] (x y : R) := -(9+10*x+5*x^2+(1+7*x-x^2)*y)
private abbrev barTheta {R : Type*} [Ring R] (x y : R) := -4-2*x-x^2-y
private lemma mult {K : Type*} [Field K] (x y : 𝓞 K)
    (A : x ^ 3 = 5) (B : y ^ 2 + (4 + 2 * x + x ^ 2) * y + (12 + 7 * x + 4 * x ^ 2) = 0)
    (e : Basis (Fin 6) ℤ (𝓞 K)) (E : ⇑e = ![1, x, x ^ 2, y, x * y, x ^ 2 * y]) :
    let c : Fin 6 → Fin 6 → Fin 6 → ℤ := ![![![1,0,0,0,0,0],
        ![0,1,0,0,0,0],
        ![0,0,1,0,0,0],
        ![0,0,0,1,0,0],
        ![0,0,0,0,1,0],
        ![0,0,0,0,0,1]],
      ![![0,1,0,0,0,0],
        ![0,0,1,0,0,0],
        ![5,0,0,0,0,0],
        ![0,0,0,0,1,0],
        ![0,0,0,0,0,1],
        ![0,0,0,5,0,0]],
      ![![0,0,1,0,0,0],
        ![5,0,0,0,0,0],
        ![0,5,0,0,0,0],
        ![0,0,0,0,0,1],
        ![0,0,0,5,0,0],
        ![0,0,0,0,5,0]],
      ![![0,0,0,1,0,0],
        ![0,0,0,0,1,0],
        ![0,0,0,0,0,1],
        ![-12,-7,-4,-4,-2,-1],
        ![-20,-12,-7,-5,-4,-2],
        ![-35,-20,-12,-10,-5,-4]],
      ![![0,0,0,0,1,0],
        ![0,0,0,0,0,1],
        ![0,0,0,5,0,0],
        ![-20,-12,-7,-5,-4,-2],
        ![-35,-20,-12,-10,-5,-4],
        ![-60,-35,-20,-20,-10,-5]],
      ![![0,0,0,0,0,1],
        ![0,0,0,5,0,0],
        ![0,0,0,0,5,0],
        ![-35,-20,-12,-10,-5,-4],
        ![-60,-35,-20,-20,-10,-5],
        ![-100,-60,-35,-25,-20,-10]]]
    ∀ i j, e i*e j=∑ k, c i j k • e k := by
  dsimp only; intro i j; rw [E]; fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ,zsmul_eq_mul] <;>
    first
    | linear_combination (1)*A
    | linear_combination (y)*A
    | linear_combination (x)*A
    | linear_combination (x*y)*A
    | linear_combination (1)*B
    | linear_combination (- 4 - y)*A+(x)*B
    | linear_combination (- 7 - 4*x - 2*y - x*y)*A+(x^2)*B
    | linear_combination (- 12 - 7*x - 4*x^2 - 4*y - 2*x*y - x^2*y)*A+(x^3)*B
    | linear_combination (- 20 - 12*x - 7*x^2 - 4*x^3 - 5*y - 4*x*y - 2*x^2*y - x^3*y)*A+(x^4)*B
    | ring

private abbrev residues : Fin 6 → Fin 6 → ZMod 13 := fun i ↦
  let x : ZMod 13 := ![7,7,8,8,11,11] i; let y : ZMod 13 := ![10,1,4,3,7,2] i
  ![1,x,x^2,y,x*y,x^2*y]
private lemma maps {K : Type*} [Field K] (x y : 𝓞 K)
    (A : x ^ 3 = 5) (B : y ^ 2 + (4 + 2 * x + x ^ 2) * y + (12 + 7 * x + 4 * x ^ 2) = 0)
    (e : Basis (Fin 6) ℤ (𝓞 K)) (E : ⇑e = ![1, x, x ^ 2, y, x * y, x ^ 2 * y]) :
    ∃ h : Fin 6 → (𝓞 K →+* ZMod 13), ∀ i, h i x = (![7,7,8,8,11,11]:Fin 6 → ZMod 13) i ∧
      h i y = (![10,1,4,3,7,2]:Fin 6 → ZMod 13) i := by
  let c : Fin 6 → Fin 6 → Fin 6 → ℤ := ![![![1,0,0,0,0,0],
        ![0,1,0,0,0,0],
        ![0,0,1,0,0,0],
        ![0,0,0,1,0,0],
        ![0,0,0,0,1,0],
        ![0,0,0,0,0,1]],
      ![![0,1,0,0,0,0],
        ![0,0,1,0,0,0],
        ![5,0,0,0,0,0],
        ![0,0,0,0,1,0],
        ![0,0,0,0,0,1],
        ![0,0,0,5,0,0]],
      ![![0,0,1,0,0,0],
        ![5,0,0,0,0,0],
        ![0,5,0,0,0,0],
        ![0,0,0,0,0,1],
        ![0,0,0,5,0,0],
        ![0,0,0,0,5,0]],
      ![![0,0,0,1,0,0],
        ![0,0,0,0,1,0],
        ![0,0,0,0,0,1],
        ![-12,-7,-4,-4,-2,-1],
        ![-20,-12,-7,-5,-4,-2],
        ![-35,-20,-12,-10,-5,-4]],
      ![![0,0,0,0,1,0],
        ![0,0,0,0,0,1],
        ![0,0,0,5,0,0],
        ![-20,-12,-7,-5,-4,-2],
        ![-35,-20,-12,-10,-5,-4],
        ![-60,-35,-20,-20,-10,-5]],
      ![![0,0,0,0,0,1],
        ![0,0,0,5,0,0],
        ![0,0,0,0,5,0],
        ![-35,-20,-12,-10,-5,-4],
        ![-60,-35,-20,-20,-10,-5],
        ![-100,-60,-35,-25,-20,-10]]]
  have M := mult x y A B e E; have eq : ∀ i j, e i*e j=∑ k, c i j k • e k := M
  have V : ∀ i j k : Fin 6, residues i j*residues i k=∑ l, c j k l • residues i l := by
    decide +kernel
  have aux (i : Fin 6) := makeMap e c eq 0 (by rw [E]; rfl) (residues i) rfl (V i)
  choose h H using aux; refine ⟨h,fun i ↦ ⟨?_,?_⟩⟩
  · simpa [E,residues] using H i 1
  · simpa [E,residues] using H i 3
private lemma betaNorm {K : Type*} [Field K] (x y : 𝓞 K)
    (A : x ^ 3 = 5) (B : y ^ 2 + (4 + 2 * x + x ^ 2) * y + (12 + 7 * x + 4 * x ^ 2) = 0)
    (e : Basis (Fin 6) ℤ (𝓞 K)) (E : ⇑e = ![1, x, x ^ 2, y, x * y, x ^ 2 * y]) :
    Algebra.norm ℤ (-(9+10*x+5*x^2+(1+7*x-x^2)*y))=13 := by
  let g := -(9+10*x+5*x^2+(1+7*x-x^2)*y); let m : Matrix (Fin 6) (Fin 6) ℤ :=
      !![-9,-25,-50,117,205,355;
    -10,-9,-25,71,117,205;
    -5,-10,-9,41,71,117;
    -1,5,-35,20,30,75;
    -7,-1,5,15,20,30;
    1,-7,-1,6,15,20]
  have V (j : Fin 6) : g*e j=∑ i, (m i j) • e i := by
    rw [E]; fin_cases j <;> norm_num [m,g,Fin.sum_univ_succ,zsmul_eq_mul] <;> first
    | linear_combination (- 5 + y)*A
    | linear_combination (- 10 - 5*x - 7*y + x*y)*A
    | linear_combination (21 - 4*x + 5*y - x*y)*A+(- 1 - 7*x + x^2)*B
    | linear_combination (41 + 21*x - 4*x^2 + 6*y + 5*x*y - x^2*y)*A+(- x - 7*x^2 + x^3)*B
    | linear_combination (71 + 41*x + 21*x^2 - 4*x^3 + 15*y + 6*x*y + 5*x^2*y - x^3*y)*A+(-
        x^2 - 7*x^3 + x^4)*B
    | ring
  have M : Algebra.leftMulMatrix e g=m := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,V]; simp only [map_sum,map_smul,Basis.repr_self]
    simp [Finsupp.single_apply]
  change Algebra.norm ℤ g=_; rw [Algebra.norm_eq_matrix_det e,M]; decide +kernel
private lemma barNorm {K : Type*} [Field K] (x y : 𝓞 K)
    (A : x ^ 3 = 5) (B : y ^ 2 + (4 + 2 * x + x ^ 2) * y + (12 + 7 * x + 4 * x ^ 2) = 0)
    (e : Basis (Fin 6) ℤ (𝓞 K)) (E : ⇑e = ![1, x, x ^ 2, y, x * y, x ^ 2 * y]) :
    Algebra.norm ℤ (-(9+10*x+5*x^2+(1+7*x-x^2)*(-4-2*x-x^2-y)))=13 := by
  let g := -(9+10*x+5*x^2+(1+7*x-x^2)*(-4-2*x-x^2-y)); let m : Matrix (Fin 6) (Fin 6) ℤ :=
      !![20,30,75,-117,-205,-355;
    15,20,30,-71,-117,-205;
    6,15,20,-41,-71,-117;
    1,-5,35,-9,-25,-50;
    7,1,-5,-10,-9,-25;
    -1,7,1,-5,-10,-9]
  have V (j : Fin 6) : g*e j=∑ i, (m i j) • e i := by
    rw [E]; fin_cases j <;> norm_num [m,g,Fin.sum_univ_succ,zsmul_eq_mul] <;> first
    | linear_combination (5 - x)*A
    | linear_combination (6 + 5*x - x^2 - y)*A
    | linear_combination (15 + 6*x + 5*x^2 - x^3 + 7*y - x*y)*A
    | linear_combination (- 21 + 4*x)*A+(1 + 7*x - x^2)*B
    | linear_combination (- 41 - 21*x + 4*x^2 - 5*y)*A+(x + 7*x^2 - x^3)*B
    | linear_combination (- 71 - 41*x - 21*x^2 + 4*x^3 - 10*y - 5*x*y)*A+(x^2 + 7*x^3 - x^4)*B
  have M : Algebra.leftMulMatrix e g=m := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,V]; simp only [map_sum,map_smul,Basis.repr_self]
    simp [Finsupp.single_apply]
  change Algebra.norm ℤ g=_; rw [Algebra.norm_eq_matrix_det e,M]; decide +kernel
private lemma pairNorm {k K : Type*} [Field k] [Field K] [Algebra k K] (w : K)
    (W : w ^ 2 + w + 1 = 0) (b : Basis (Fin 2) k K) (E : ⇑b = ![1, w]) (u v : k) :
    Algebra.norm k (algebraMap k K u+algebraMap k K v*w)=u^2-u*v+v^2 := by
  let z := algebraMap k K u+algebraMap k K v*w; let m : Matrix (Fin 2) (Fin 2) k := !![u,-v;v,u-v]
  have V (j : Fin 2) : z*b j=∑ i, m i j • b i := by
    rw [E]; fin_cases j
    · simp [z,m,Fin.sum_univ_two,Algebra.smul_def]
    · change z*w=_
      simp [z,m,Fin.sum_univ_two,Algebra.smul_def]
      linear_combination algebraMap k K v*W
  have M : Algebra.leftMulMatrix b z=m := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,V]; fin_cases i <;> simp
  change Algebra.norm k z=_; rw [Algebra.norm_eq_matrix_det b,M,Matrix.det_fin_two]; dsimp [m]; ring

/-- **A relative norm above thirteen in the normal closure of the pure cubic of five.**
Let $K/k$ be an extension of number fields, let $t\in k$ with $t^3=5$, and let $\omega\in K$ with
$\omega^2+\omega+1=0$ such that $1,\omega$ is a $k$-basis of $K$. Let $\sigma$ be an automorphism
of $K$ over $\mathbb Q$ with $\sigma(t)=\omega t$ and $\sigma(\omega)=\omega$. Put $\pi=2-t$,
$\theta=(\omega-1)/\pi$, $\beta=-(9+10t+5t^2+(1+7t-t^2)\theta)$, $\delta=\pi/\sigma(\pi)$ and
$\gamma=\sigma^2(\beta)/\delta^2$. Then the norm from $K$ to $k$ of $\gamma$ is
$N_{K/k}(\gamma)=2+t$, in $k$ one has $13=(2+t)(-3+2t)(2+2t+t^2)$, and
$3\gamma=37-7t-8t^2+(26-20t+5t^2)\omega$. Taking $k=\mathbb Q(t)$ gives the case of the
splitting field of $X^3-5$ over $\mathbb Q$.

Source: K. Conrad, [*The splitting field of X³−5 over ℚ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw5.pdf),
pp. 5–6, 8, (9)–(11), for the marked elements and norm target. The oriented formula and
its exact coordinate witness are derived here. -/
public theorem a_relative_norm_witness_over_thirteen_in_the_splitting_field_of_x_cubed_minus_five
    {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (t : k) (T : t ^ 3 = 5) (w : K) (W : w ^ 2 + w + 1 = 0)
    (b : Basis (Fin 2) k K) (E : ⇑b = ![1, w]) (σ : K ≃ₐ[ℚ] K)
    (S : σ (algebraMap k K t) = algebraMap k K t * w) (V : σ w = w) :
    let x := algebraMap k K t; let π := 2-x; let θ := (w-1)/π
    let β := -(9+10*x+5*x^2+(1+7*x-x^2)*θ); let δ := π/σ π
    let γ := (σ^2) β/δ^2
    Algebra.norm k γ=2+t ∧ 13=(2+t)*(-3+2*t)*(2+2*t+t^2) ∧
      3*γ=37-7*x-8*x^2+(26-20*x+5*x^2)*w := by
  let x := algebraMap k K t; let π := 2-x; let θ := (w-1)/π; let β := beta x θ
  let δ := π/σ π; let γ := (σ^2) β/δ^2
  have A : x^3=5 := by simpa [x,map_ofNat] using congrArg (algebraMap k K) T
  have nz : π≠0 := by intro N; have eq := sub_eq_zero.mp N; rw [← eq] at A; norm_num at A
  have nz' : σ π≠0 := by simpa only [map_zero] using σ.injective.ne nz
  have inv : (4+2*x+x^2)*π=3 := by dsimp [π]; linear_combination -A
  have pot : 3*θ=(4+2*x+x^2)*(w-1) := by dsimp [θ]; field_simp; linear_combination -(w-1)*inv
  let u (x w : K) := 2-5*x-4*x^2+(-29-25*x-11*x^2)*w
  have B : 3*β=u x w := by
    dsimp [β,beta,u]; linear_combination -(1+7*x-x^2)*pot + (5 - x - 5*w + x*w)*A
  have rot : (σ^2) x=x*w^2 := by rw [pow_two σ,AlgEquiv.mul_apply,S,map_mul,S,V]; ring
  have rotw : (σ^2) w=w := by rw [pow_two σ,AlgEquiv.mul_apply,V,V]
  have B2 := congrArg (fun a : K ↦ (σ^2) a) B
  dsimp only [u] at B2; simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,rot,rotw] at B2
  let a (t : k) := 37-7*t-8*t^2; let c (t : k) := 26-20*t+5*t^2
  have Z : 3*γ=algebraMap k K (a t)+algebraMap k K (c t)*w := by
    calc
      _ = (3*((σ^2) β)*(σ π)^2)/π^2 := by dsimp only [γ,δ]; field_simp
      _ = _ := by
        apply (div_eq_iff (pow_ne_zero 2 nz)).mpr; rw [B2]
        rw [show σ π=2-x*w by simp [π,S,x,map_ofNat]]
        simp only [a,c,map_add,map_sub,map_mul,map_pow,map_ofNat]; change
            _=(37-7*x-8*x^2+(26-20*x+5*x^2)*w)*π^2
        dsimp only [π]; linear_combination (28 + 4*x + 44*w - 16*x*w)*A+(196*x - 33*x^2 -
            53*x^3 + 4*x^4 - 100*x*w - 93*x^2*w + 49*x^3*w + 7*x^4*w + 128*x^2*w^2 + 4*x^3*w^2 -
            11*x^4*w^2 - 44*x^2*w^3 - 53*x^3*w^3 + 4*x^4*w^3 + 44*x^3*w^4 + 7*x^4*w^4 -
            11*x^4*w^5)*W
  have NN := congrArg (Algebra.norm k) Z
  rw [pairNorm w W b E,map_mul,show (3:K)=algebraMap k K 3 by rw [map_ofNat],
    Algebra.norm_algebraMap,
    Module.finrank_eq_card_basis b,Fintype.card_fin] at NN
  change Algebra.norm k γ=2+t ∧ 13=(2+t)*(-3+2*t)*(2+2*t+t^2) ∧ _
  refine ⟨?_,?_,?_⟩
  · dsimp only [a,c] at NN; linear_combination (NN + (- 213 + 129*t)*T)/9
  · linear_combination (- 5 - 2*t)*T
  · change 3*γ=_; simpa [a,c,x,map_ofNat] using Z


/-- **The six primes over thirteen in the cube root of five closure and their contractions.**
Let $K/k$ be an extension of number fields and $j:\mathcal O_k\to\mathcal O_K$ the induced map.
Let $t\in\mathcal O_k$ with $t^3=5$ such that $1,t,t^2$ is a $\mathbb Z$-basis of $\mathcal O_k$,
and write $x=j(t)$. Let $\omega,\theta\in\mathcal O_K$ with $\omega^2+\omega+1=0$ and
$(2-x)\theta=\omega-1$, such that $1,x,x^2,\theta,x\theta,x^2\theta$ is a $\mathbb Z$-basis of
$\mathcal O_K$, and put $\beta=-(9+10x+5x^2+(1+7x-x^2)\theta)$. Then there are six ring maps
$h_0,\dots,h_5:\mathcal O_K\to\mathbb Z/13$ with pairwise distinct kernels $P_0,\dots,P_5$, and
three pairwise distinct ideals $q_0,q_1,q_2$ of $\mathcal O_k$, such that: each $P_i$ is maximal of
absolute norm $13$; the labels $(h_i(x),h_i(\omega))$ are $(7,3),(7,9),(8,3),(8,9),(11,3),(11,9)$
for $i=0,\dots,5$; $j^{-1}(P_i)$ is $q_0$, $q_1$ or $q_2$ according as the first label is $7$, $8$
or $11$; each $q_l$ is maximal of absolute norm $13$; $P_0\cdots P_5=(13)$ in $\mathcal O_K$ and
$q_0q_1q_2=(13)$ in $\mathcal O_k$; $(\beta)=P_1$, the prime with labels $(7,9)$; and for every
ring automorphism $\tau$ of $\mathcal O_K$ with $\tau(x)=x$ and $\tau(\omega)=\omega^2$,
$(\tau(\beta))=P_0$, the prime with labels $(7,3)$.

Source: K. Conrad, [*The splitting field of X³−5 over ℚ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw5.pdf),
pp. 5–6 and 8. The residue labels, pairings and identification of the conjugate are derived here. -/
public theorem the_six_residue_labels_over_thirteen_in_the_cube_root_of_five_closure
    {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (t : 𝓞 k) (T : t ^ 3 = 5) (b : Basis (Fin 3) ℤ (𝓞 k)) (B0 : ⇑b = ![1, t, t ^ 2])
    (w y : 𝓞 K) (e : Basis (Fin 6) ℤ (𝓞 K)) :
    let j := RingOfIntegers.mapRingHom (algebraMap k K); let x := j t
    w^2+w+1=0 → (2-x)*y=w-1 → ⇑e=![1,x,x^2,y,x*y,x^2*y] →
    let β := -(9+10*x+5*x^2+(1+7*x-x^2)*y)
    ∃ (h : Fin 6 → (𝓞 K →+* ZMod 13)) (q : Fin 3 → Ideal (𝓞 k)), let P i := RingHom.ker (h i)
      Function.Injective P ∧ Function.Injective q ∧
      (∀ i, (P i).IsMaximal ∧ (P i).absNorm=13 ∧ h i x=(![7,7,8,8,11,11]:Fin 6 → ZMod 13) i ∧
        h i w=(![3,9,3,9,3,9]:Fin 6 → ZMod 13) i ∧
        (P i).comap j=q ((![0,0,1,1,2,2]:Fin 6 → Fin 3) i)) ∧
      (∀ l, (q l).IsMaximal ∧ (q l).absNorm=13) ∧ (∏ i, P i)=span {(13:𝓞 K)} ∧
      (∏ i, q i)=span {(13:𝓞 k)} ∧ span {β}=P 1 ∧
      (∀ τ : 𝓞 K ≃+* 𝓞 K, τ x=x → τ w=w^2 → span {τ β}=P 0) := by
  let j := RingOfIntegers.mapRingHom (algebraMap k K); let x := j t
  dsimp only; intro W Y E; change (2-x)*y=w-1 at Y
  have A : x^3=5 := by simpa [x,map_ofNat] using congrArg j T
  have ne : 2-x≠0 := by intro N; rw [← sub_eq_zero.mp N] at A; norm_num at A
  have pi : (2-x)*(4+2*x+x^2)=3 := by linear_combination -A
  have pv : (2-x)^2*(12+7*x+4*x^2)=3 := by linear_combination (4*x-9)*A
  have B : y^2+(4+2*x+x^2)*y+(12+7*x+4*x^2)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 ne)
    linear_combination ((2-x)*y+w+2)*Y+W+(2-x)*y*pi+pv
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨h,H⟩ := maps x y A B e E; let P i := RingHom.ker (h i)
  let xs : Fin 6 → ZMod 13 := ![7,7,8,8,11,11]; let ws : Fin 6 → ZMod 13 := ![3,9,3,9,3,9]
  let ys : Fin 6 → ZMod 13 := ![10,1,4,3,7,2]
  have X (i) : h i x=xs i := (H i).1; have F (i) : h i y=ys i := (H i).2
  have V (i) : h i w=ws i := by
    rw [show w=(2-x)*y+1 by linear_combination -Y,map_add,map_mul,map_sub,map_one,map_ofNat,X,F]
    exact (show ∀ i, (2-xs i)*ys i+1=ws i by decide) i
  have inj : Function.Injective P := by
    intro i l hi; have D := kernelLabels _ _ hi x; rw [X,X] at D
    have Q := kernelLabels _ _ hi w; rw [V,V] at Q
    exact (show Function.Injective (fun i ↦ (xs i,ws i)) by decide) (Prod.ext D Q)
  have up := split (by rw [Module.finrank_eq_card_basis e,Fintype.card_fin]) h inj
  let pick : Fin 3 → Fin 6 := ![0,2,4]; let row : Fin 6 → Fin 3 := ![0,0,1,1,2,2]
  let lo (i : Fin 3) := (h (pick i)).comp j; let q i := RingHom.ker (lo i)
  have low (i : Fin 3) : lo i t=xs (pick i) := X (pick i)
  have loInj : Function.Injective q := by
    intro i l L; have h := kernelLabels _ _ L t; rw [low,low] at h
    exact (show Function.Injective (fun i ↦ xs (pick i)) by decide) h
  have lower := split (by rw [Module.finrank_eq_card_basis b,Fintype.card_fin]) lo loInj
  have contract (i : Fin 6) : (P i).comap j=q (row i) := by
    let g := (h i).comp j
    have same : g t=lo (row i) t := (X i).trans
      (((show ∀ i, xs i=xs (pick (row i)) by decide) i).trans (low _).symm)
    have C (l : Fin 3) : g (b l)=lo (row i) (b l) := by rw [B0]; fin_cases l <;> simp [same]
    have eq : g=lo (row i) := by
      ext z; rw [← b.sum_repr z]; simp only [map_sum,map_zsmul,C]
    exact congrArg RingHom.ker eq
  have betaP : span {beta x y}=P 1 := by
    apply normExt ?_ _ (by rw [(up.1 1).2]; decide)
    · rw [span_singleton_le_iff_mem]; change (h 1) (beta x y)=0
      simp only [beta,map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,X,F]; decide
    · rw [absNorm_span_singleton,betaNorm x y A B e E,(up.1 1).2]; rfl
  refine ⟨h,q,inj,loInj,fun i ↦ ⟨(up.1 i).1,(up.1 i).2,X i,V i,contract i⟩,
    lower.1,up.2,lower.2,betaP,?_⟩
  intro τ tx tw; change τ x=x at tx
  have TY : τ y=barTheta x y := by
    have Z := congrArg τ Y; simp only [map_mul,map_sub,map_one,map_ofNat,tx,tw] at Z
    apply mul_left_cancel₀ ne; dsimp [barTheta]; linear_combination Z+Y+pi+W
  change span {τ (beta x y)}=P 0
  rw [show τ (beta x y)=beta x (barTheta x y) by simp [beta,tx,TY,map_ofNat]]
  apply normExt ?_ _ (by rw [(up.1 0).2]; decide)
  · rw [span_singleton_le_iff_mem]; change h 0 (beta x (barTheta x y))=0
    simp only [beta,barTheta,map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,X,F]; decide
  · rw [absNorm_span_singleton,barNorm x y A B e E,(up.1 0).2]; rfl

end MetaMathlibExt
