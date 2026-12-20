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
open scoped NumberField BigOperators Pointwise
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

private abbrev mc : Fin 6 → Fin 6 → Fin 6 → ℤ := ![![![1,0,0,0,0,0],
      ![0,1,0,0,0,0],
      ![0,0,1,0,0,0],
      ![0,0,0,1,0,0],
      ![0,0,0,0,1,0],
      ![0,0,0,0,0,1]],
    ![![0,1,0,0,0,0],
      ![-1,2,-2,0,0,-1],
      ![-3,1,-2,3,-1,0],
      ![0,0,0,0,1,0],
      ![0,0,1,-1,2,-1],
      ![-3,1,0,-6,2,-2]],
    ![![0,0,1,0,0,0],
      ![-3,1,-2,3,-1,0],
      ![0,0,-2,11,-5,2],
      ![0,0,0,0,0,1],
      ![-3,1,0,-6,2,-2],
      ![-11,5,-2,-11,5,-4]],
    ![![0,0,0,1,0,0],
      ![0,0,0,0,1,0],
      ![0,0,0,0,0,1],
      ![-1,0,0,-1,0,0],
      ![0,-1,0,0,-1,0],
      ![0,0,-1,0,0,-1]],
    ![![0,0,0,0,1,0],
      ![0,0,1,-1,2,-1],
      ![-3,1,0,-6,2,-2],
      ![0,-1,0,0,-1,0],
      ![1,-2,1,1,-2,2],
      ![6,-2,2,3,-1,2]],
    ![![0,0,0,0,0,1],
      ![-3,1,0,-6,2,-2],
      ![-11,5,-2,-11,5,-4],
      ![0,0,-1,0,0,-1],
      ![6,-2,2,3,-1,2],
      ![11,-5,4,0,0,2]]]
private abbrev xs : Fin 6 → ZMod 19 := ![4,4,6,6,9,9]
private abbrev ws : Fin 6 → ZMod 19 := ![7,11,7,11,7,11]
private abbrev ys : Fin 6 → ZMod 19 := ![18,11,12,1,14,17]
private abbrev weights (i : Fin 6) : Fin 6 → ZMod 19 :=
  ![1,xs i,ys i,ws i,ws i*xs i,ws i*ys i]
private lemma table {K : Type*} [Field K] [NumberField K] (x w y : 𝓞 K)
    (A : x ^ 3 = 7) (B : w ^ 2 + w + 1 = 0) (Y : 3 * y = (w - 1) * (1 - x) ^ 2)
    (e : Basis (Fin 6) ℤ (𝓞 K)) (E : ⇑e = ![1, x, y, w, w * x, w * y]) :
    ∀ i j, e i * e j = ∑ k, mc i j k • e k := by
  let v : Fin 6 → 𝓞 K := ![3,3*x,(w-1)*(1-x)^2,3*w,3*(x*w),w*(w-1)*(1-x)^2]
  have V (i : Fin 6) : 3*e i=v i := by
    rw [E]; fin_cases i <;> dsimp [v] <;>
      first | linear_combination Y | linear_combination w*Y | ring
  have M (i j : Fin 6) : v i*v j=3*∑ k, mc i j k • v k := by
    fin_cases i <;> fin_cases j <;> norm_num [v,mc,Fin.sum_univ_succ,zsmul_eq_mul] <;> first
    | linear_combination (3 - 6*x + 3*x^2)*B
    | linear_combination (- 3 + 3*w)*A
    | linear_combination (- 3 - 6*w)*A+(6 - 9*x + 3*x^3)*B
    | linear_combination (12*w - 3*x*w)*A+(- 5 + 8*x - 4*x^3 + x^4)*B
    | linear_combination (- 12 + 3*x - 12*w + 3*x*w)*A+(9 - 12*x - 6*x^2 + 12*x^3 - 3*x^4 + w
        - 4*x*w + 6*x^2*w - 4*x^3*w + x^4*w)*B
    | linear_combination (9)*B
    | linear_combination (9*x)*B
    | linear_combination (- 3 + 6*x - 3*x^2 + 3*w - 6*x*w + 3*x^2*w)*B
    | linear_combination (- 6 + 12*x + 3*x^2)*B
    | linear_combination (6 + 3*w)*A+(- 6 + 6*x + 6*x^2 - 6*x^3 + 3*x*w - 6*x^2*w + 3*x^3*w)*B
    | linear_combination (12 - 3*x)*A+(- 3 + 12*x^2 - 12*x^3 + 3*x^4 - 3*w + 12*x*w - 18*x^2*w
        + 12*x^3*w - 3*x^4*w + w^2 - 4*x*w^2 + 6*x^2*w^2 - 4*x^3*w^2 + x^4*w^2)*B
    | ring
  intro i j; apply mul_left_cancel₀ (show (3*3:𝓞 K)≠0 by norm_num)
  calc
    _ = (3*e i)*(3*e j) := by ring
    _ = 3*(∑ k, mc i j k • v k) := by rw [V,V,M]
    _ = _ := by simp only [← V,← mul_smul_comm,← Finset.mul_sum,mul_assoc]
private lemma elementNorm {K : Type*} [Field K] (y : 𝓞 K)
    (e : Basis (Fin 6) ℤ (𝓞 K)) (yE : e 2 = y) (C : ∀ i j, e i * e j = ∑ k, mc i j k • e k) :
    Algebra.norm ℤ (y-1)=532 := by
  let m : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of (fun i j ↦ mc 2 j i) - 1
  have M : Algebra.leftMulMatrix e (y-1)=m := by
    rw [map_sub,map_one]; apply congrArg (fun t ↦ t-1); ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul,← yE,C]; simp only [map_sum,map_smul,Basis.repr_self]
    simp [Finsupp.single_apply]
  rw [Algebra.norm_eq_matrix_det e,M]; decide +kernel
private lemma regular {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (R : finrank ℚ K = 6)
    (P : Fin 6 → Ideal (𝓞 K)) (I : Function.Injective P)
    (M : ∀ i, (P i).IsMaximal ∧ (P i).absNorm = 19) :
    ∀ i j, ∃! g : K ≃ₐ[ℚ] K, g • P i=P j := by
  classical
  let G := K ≃ₐ[ℚ] K; let _ := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 K) ℚ K
  let p := span {(19:ℤ)}; have L (i) : (P i).LiesOver p := by
    constructor; have h := span_singleton_absNorm (I:=P i) (by rw [(M i).2]; decide)
    simpa only [(M i).2,Nat.cast_ofNat] using h
  intro i; have X (j) : ∃ g : G, g • P i=P j := by
    let _ := (M i).1.isPrime; let _ := (M j).1.isPrime; let _ := L i; let _ := L j
    exact exists_smul_eq_of_isGaloisGroup p _ _ G
  choose g H using X
  have inj : Function.Injective g := fun a b h ↦ I ((H a).symm.trans ((congrArg (· • P i)
      h).trans (H b)))
  have sur := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,R]⟩).2
  intro j; refine ⟨g j,H j,?_⟩; intro d D; obtain ⟨k,rfl⟩ := sur d; exact congrArg g (I ((H
      k).symm.trans D))

/-- **The prime over nineteen selected by a marked integer in the cubic normal closure.**
Let $K$ be a Galois number field and let $t,\omega,\theta$ be integers of $K$ with $t^3=7$,
$\omega^2+\omega+1=0$ and $3\theta=(\omega-1)(1-t)^2$, such that
$(1,t,\theta,\omega,\omega t,\omega\theta)$ is a $\mathbb Z$-basis of the ring of integers of $K$
(this integral basis is a hypothesis; the theorem does not construct it). Then there are six ring
homomorphisms from the ring of integers to $\mathbb F_{19}$ that send $(t,\omega)$ to the six pairs
of $\{4,6,9\}\times\{7,11\}$, taken in lexicographic order, and send $\theta$ to
$18,11,12,1,14,17$ respectively. Their kernels are six distinct maximal ideals, each of norm $19$,
and their product is $(19)$. The norm of $\theta-1$ over $\mathbb Z$ is $532$. The only one of
these kernels that divides $(\theta-1)$ is the one with $(t,\omega)\mapsto(6,11)$, and its square
does not divide $(\theta-1)$. For every ordered pair of these kernels there is exactly one
$\mathbb Q$-automorphism of $K$ taking the first to the second.

Source: K. Conrad, [*The splitting field of X³−7 over ℚ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw7.pdf),
pp. 3–4, (7), and Theorem 3, p. 5. The six residue labels and regular action are derived here. -/
public theorem the_marked_prime_above_nineteen_in_the_splitting_field_of_x_cubed_minus_seven
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (x w y : 𝓞 K)
    (A : x ^ 3 = 7) (B : w ^ 2 + w + 1 = 0) (Y : 3 * y = (w - 1) * (1 - x) ^ 2)
    (e : Basis (Fin 6) ℤ (𝓞 K)) (E : ⇑e = ![1, x, y, w, w * x, w * y]) :
    ∃ h : Fin 6 → (𝓞 K →+* ZMod 19), let P i := RingHom.ker (h i)
      Function.Injective P ∧ (∀ i, (P i).IsMaximal ∧ (P i).absNorm=19 ∧
        h i x=(![4,4,6,6,9,9]:Fin 6 → ZMod 19) i ∧ h i w=(![7,11,7,11,7,11]:Fin 6 → ZMod 19) i ∧
        h i y=(![18,11,12,1,14,17]:Fin 6 → ZMod 19) i) ∧
      (∏ i, P i)=span {(19:𝓞 K)} ∧ Algebra.norm ℤ (y-1)=532 ∧
      (∀ i, P i∣span {y-1} ↔ i=3) ∧ ¬(P 3)^2∣span {y-1} ∧
      (∀ i j, ∃! g : K ≃ₐ[ℚ] K, g • P i=P j) := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have C := table x w y A B Y e E
  have V : ∀ r i j : Fin 6, weights r i*weights r j=∑ k, mc i j k • weights r k := by
    decide +kernel
  have A (r : Fin 6) := makeMap e mc C 0 (by rw [E]; rfl) (weights r) rfl (V r)
  choose h H using A; let P i := RingHom.ker (h i)
  have X (i) : h i x=xs i := by simpa [E,weights] using H i 1
  have W (i) : h i w=ws i := by simpa [E,weights] using H i 3
  have F (i) : h i y=ys i := by simpa [E,weights] using H i 2
  have inj : Function.Injective P := by
    intro i j D; have S := kernelLabels _ _ D x; have T := kernelLabels _ _ D w
    rw [X,X] at S; rw [W,W] at T
    exact (show Function.Injective (fun i ↦ (xs i,ws i)) by decide) (Prod.ext S T)
  have rank := (Module.finrank_eq_card_basis e).trans (Fintype.card_fin 6)
  have U := split rank h inj; have N := elementNorm y e (by rw [E]; rfl) C
  refine ⟨h,inj,fun i ↦ ⟨(U.1 i).1,(U.1 i).2,X i,W i,F i⟩,U.2,N,?_,?_,
    regular (by rw [← RingOfIntegers.rank]; exact rank) P inj U.1⟩
  · intro i; rw [dvd_iff_le,span_singleton_le_iff_mem]; change h i (y-1)=0 ↔ _
    rw [map_sub,map_one,F]; exact (show ∀ i, ys i-1=0 ↔ i=3 by decide) i
  · intro D; have H := Ideal.absNorm_dvd_absNorm_of_le (dvd_iff_le.mp D)
    rw [map_pow,(U.1 3).2,absNorm_span_singleton,N] at H; exact (by decide : ¬19^2∣(532:ℕ)) H

end MetaMathlibExt
