/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic

open Finset Polynomial ArithmeticFunction

namespace MetaMathlibExt
namespace ThirteenSpectrum

private noncomputable def z := Complex.exp (2*Real.pi*Complex.I/12)
private lemma primitive : IsPrimitiveRoot z 12 := Complex.isPrimitiveRoot_exp 12 (by decide)

/-- The possible values at two of the six odd characters of conductor thirteen. -/
public noncomputable def atTwo (j : Fin 6) : ℂ := z^(2*j.val+1)
private lemma sixth (j : Fin 6) : atTwo j^6 = -1 := by
  have h : z^6 = -1 :=
    (sq_eq_one_iff.mp (show (z^6)^2=1 by rw [←pow_mul]; exact primitive.pow_eq_one)).resolve_left
    (primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  rw [atTwo,←pow_mul,show (2*j.val+1)*6=12*j.val+6 by omega,pow_add,pow_mul,
    primitive.pow_eq_one,one_pow,one_mul,h]
private lemma twelfth (j : Fin 6) : atTwo j^12=1 := by
  rw [show 12=6*2 by decide,pow_mul,sixth]; norm_num
private lemma distinct : Function.Injective atTwo := by
  intro j k h
  have eq : 2*j.val+1=2*k.val+1 := primitive.pow_inj (by omega) (by omega) h
  exact Fin.ext (by omega)

private def lg : Fin 13 → ℕ := ![0,0,1,4,2,9,5,11,3,8,10,7,6]

/-- An odd character on natural numbers, extended by zero at multiples of thirteen. -/
public noncomputable def chi (j : Fin 6) (n : ℕ) : ℂ :=
  let a : Fin 13 := ⟨n%13,Nat.mod_lt _ (by decide)⟩
  if a=0 then 0 else atTwo j ^ lg a

private lemma chi_one (j : Fin 6) : chi j 1=1 := by simp [chi,lg]
private lemma chi_mul (j : Fin 6) (a b : ℕ) : chi j (a*b)=chi j a*chi j b := by
  let x : ZMod 13 := a; let y : ZMod 13 := b
  have h (v w : Fin 13) : v≠0 → w≠0 → v*w≠0 ∧ lg (v*w)=(lg v+lg w)%12 :=
    (by decide +kernel : ∀ v w : Fin 13, v≠0 → w≠0 → v*w≠0 ∧ lg (v*w)=(lg v+lg w)%12) v w
  change (if (↑(a*b):ZMod 13)=0 then 0 else atTwo j^lg (↑(a*b):ZMod 13))=_
  rw [Nat.cast_mul]
  change (if x*y=0 then 0 else atTwo j^lg (x*y)) =
    (if x=0 then 0 else atTwo j^lg x)*(if y=0 then 0 else atTwo j^lg y)
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  obtain ⟨hn,he⟩ := h x y hx hy
  change x*y≠(0:ZMod 13) at hn
  change lg (x*y : ZMod 13)=_ at he
  simp only [hx,hy,hn,ite_false,he,←pow_add]; exact (pow_eq_pow_mod _ (twelfth j)).symm

private noncomputable def chars (j : Fin 6) : ℕ →* ℂ :=
  {toFun := chi j, map_one' := chi_one j, map_mul' := chi_mul j}
private noncomputable def natSq : ℕ →* ℂ where
  toFun n := (n:ℂ)^2
  map_one' := by simp
  map_mul' a b := by simp [mul_pow]
private noncomputable def ar (f : ℕ →* ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n=0 then 0 else f n,by simp⟩
private lemma ar_apply (f : ℕ →* ℂ) {n : ℕ} (hn : n ≠ 0) : ar f n=f n := by simp [ar,hn]
private lemma mult (f : ℕ →* ℂ) : (ar f).IsMultiplicative := by
  refine ⟨by simp [ar_apply],fun {a b} _ => ?_⟩
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ar,ha,hb]

private noncomputable def conv (u v : ℕ →* ℂ) := ar u * ar v
private lemma powers (u v : ℕ →* ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    conv u v (p^k)=∑ i ∈ range (k+1), (u p)^i*(v p)^(k-i) := by
  rw [conv, ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => ar u a*ar v b),
    Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl; intro i hi
  have hl : i≤k := by simpa using hi
  rw [Nat.pow_div hl hp.pos,ar_apply u (pow_ne_zero _ hp.ne_zero),
    ar_apply v (pow_ne_zero _ hp.ne_zero),map_pow,map_pow]

private def geom (a b : ℂ) (k : ℕ) := ∑ i ∈ range (k+1), a^i*b^(k-i)
private lemma shift (a b : ℂ) (k : ℕ) : geom a b (k+1) = a^(k+1)+b*geom a b k := by
  rw [geom,sum_range_succ,geom,mul_sum]; simp only [tsub_self,pow_zero,mul_one]
  rw [add_comm]; congr 1; apply sum_congr rfl; intro i hi
  rw [show k+1-i=(k-i)+1 by have := mem_range.mp hi; omega,pow_succ]; ring
private lemma recu (a b : ℂ) (k : ℕ) : geom a b (k+2)+a*b*geom a b k=(a+b)*geom a b (k+1) := by
  rw [shift a b (k+1),shift a b k]; ring

private lemma hecke (u v : ℕ →* ℂ) (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    conv u v (p*n)+(if p∣n then u p*v p*conv u v (n/p) else 0)=(u p+v p)*conv u v n := by
  have hm := (mult u).mul (mult v)
  obtain ⟨r,hr,nd⟩ :=
    (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one,Nat.pos_of_ne_zero hn⟩)
      |>.exists_eq_pow_mul_and_not_dvd (a:=p) (b:=n)
  let k := multiplicity p n
  change n=p^k*r at hr
  have cop : p.Coprime r := hp.coprime_iff_not_dvd.mpr nd
  have sep (l : ℕ) : conv u v (p^l*r)=geom (u p) (v p) l*conv u v r :=
    (hm.map_mul_of_coprime (cop.pow_left _)).trans (congrArg (· * conv u v r) (powers u v hp l))
  rw [hr,←mul_assoc,←pow_succ',sep,sep]
  cases k with
  | zero => simp [nd,geom,Finset.sum_range_succ,add_comm]
  | succ k =>
    rw [pow_succ' p k,mul_assoc]
    simp only [dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ hp.pos]; rw [sep]
    linear_combination conv u v r * recu (u p) (v p) k

private noncomputable def first (b : Bool) (j : Fin 6) : ℕ →* ℂ := if b then chars j else 1
private noncomputable def second (b : Bool) (j : Fin 6) : ℕ →* ℂ :=
  if b then natSq else natSq*chars j
private noncomputable def c0 (b : Bool) (j : Fin 6) : ℂ := if b then 0 else
  -(13^2:ℂ)/6 * ∑ a ∈ range 13, chi j a * (((Polynomial.bernoulli 3).eval ((a:ℚ)/13):ℚ):ℂ)

/-- Fourier coefficients of the two primitive-character Eisenstein series for each odd character. -/
public noncomputable def form (i : Bool × Fin 6) (n : ℕ) : ℂ :=
  if n=0 then c0 i.1 i.2 else conv (first i.1 i.2) (second i.1 i.2) n

/-- Prime Hecke eigenvalue of a normalized series. -/
public noncomputable def eigen (i : Bool × Fin 6) (p : ℕ) : ℂ :=
  first i.1 i.2 p+second i.1 i.2 p

private lemma normed (i : Bool × Fin 6) : form i 1 = 1 := by
  change (ar _*ar _) 1=1
  rw [ArithmeticFunction.mul_apply_one,ar_apply _ one_ne_zero,ar_apply _ one_ne_zero,
    map_one,map_one,one_mul]
private lemma at_prime (i : Bool × Fin 6) {p : ℕ} (hp : p.Prime) : form i p=eigen i p := by
  simp only [form,hp.ne_zero,ite_false]; have H := powers (first i.1 i.2) (second i.1 i.2) hp 1
  simpa [eigen,Finset.sum_range_succ,add_comm] using H
private lemma hecke_coeff (i : Bool × Fin 6) (p n : ℕ) (hp : p.Prime) :
    form i (p*n)+(if p∣n then (p:ℂ)^2*chi i.2 p*form i (n/p) else 0)=eigen i p*form i n := by
  have eq : first i.1 i.2 p*second i.1 i.2 p=(p:ℂ)^2*chi i.2 p := by
    cases i with | mk b j => cases b <;> simp [first,second,natSq,chars,mul_comm]
  by_cases hn : n=0
  · subst n; rcases i with ⟨b,j⟩; cases b <;> simp [form,c0,eigen,first,second,natSq,chars]; ring
  · have e (t : ℕ) (h : t≠0) : form i t=conv (first i.1 i.2) (second i.1 i.2) t := by simp [form,h]
    rw [e _ (mul_ne_zero hp.ne_zero hn),e n hn,←eq,eigen]
    have H := hecke (first i.1 i.2) (second i.1 i.2) p n hp hn
    by_cases h : p∣n
    · simp only [h,ite_true] at H ⊢
      rwa [e _ (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h) hp.pos).ne']
    · simpa only [h,ite_false] using H

private lemma chi_two (j : Fin 6) : chi j 2=atTwo j := by change atTwo j^1=_; simp
private lemma chi_neg (j : Fin 6) : chi j 12 = -1 := sixth j
private lemma one_ne (j : Fin 6) : atTwo j ≠ 1 := by
  intro h; have := sixth j; rw [h,one_pow] at this; norm_num at this
private lemma mixed (i j : Fin 6) : 4*atTwo i ≠ atTwo j := by
  intro h; have H := congrArg (·^6) h
  simp only [mul_pow,sixth] at H; norm_num at H
private lemma cross (i j : Fin 6) : 1+4*atTwo i ≠ 4+atTwo j := by
  intro h
  have H : atTwo j=4*atTwo i-3 := by linear_combination -h
  have a := sixth i; have b := sixth j; rw [H] at b
  exfalso
  have contra : (1:ℂ)=0 := by
    linear_combination ((1260050129408/786215287377:ℂ)*(atTwo i)^0 +
      (-10517157087232/3931076436885:ℂ)*(atTwo i)^1 +
      (8053011341312/3931076436885:ℂ)*(atTwo i)^2 +
      (27248689577984/3931076436885:ℂ)*(atTwo i)^3 +
      (-52813190004736/3931076436885:ℂ)*(atTwo i)^4 +
      (23761514921984/3931076436885:ℂ)*(atTwo i)^5)*a+((-6490888247/7862152873770:ℂ)*(atTwo i)^0 +
      (-11520921974/3931076436885:ℂ)*(atTwo i)^1 +
      (-16646019908/3931076436885:ℂ)*(atTwo i)^2 +
      (-17156306048/3931076436885:ℂ)*(atTwo i)^3 +
      (-13211334752/3931076436885:ℂ)*(atTwo i)^4 +
      (-5801151104/3931076436885:ℂ)*(atTwo i)^5)*b
  exact one_ne_zero contra

private abbrev Ix := Bool × Fin 6
private noncomputable def mu (i : Ix) := if i.1 then atTwo i.2 else 4*atTwo i.2
private noncomputable def other (i : Ix) : ℂ := if i.1 then 4 else 1
private lemma mu_inj : Function.Injective mu := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  cases a <;> cases b <;>
    simp only [mu,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq,true_and] at h ⊢
  · exact distinct ((mul_left_cancel₀ (by norm_num : (4:ℂ)≠0)) h)
  · exact (mixed i j h).elim
  · exact (mixed j i h.symm).elim
  · exact distinct h

private lemma eig2 (i : Ix) : eigen i 2 = (if i.1 then 4+atTwo i.2 else 1+4*atTwo i.2) := by
  rcases i with ⟨b,j⟩
  cases b <;> simp [eigen,first,second,chars,natSq,chi_two,show (2:ℂ)^2=4 by norm_num,add_comm]
private lemma eig2_inj : Function.Injective (fun i => eigen i 2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h; simp_rw [eig2] at h
  cases a <;> cases b <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq,true_and] at h ⊢
  · apply distinct; linear_combination h/4
  · exact (cross i j h).elim
  · exact (cross j i h.symm).elim
  · exact distinct (add_left_cancel h)

private lemma geom_step (a b : ℂ) (k : ℕ) : geom a b (k+1) - b*geom a b k = a^(k+1) := by
  rw [shift]; ring
private lemma geom_symm (a b : ℂ) (k : ℕ) : geom a b k=geom b a k := by
  unfold geom; rw [←Finset.sum_range_reflect]; apply sum_congr rfl; intro i hi
  have h := mem_range.mp hi; simp only [show k+1-1-i=k-i by omega,show k-(k-i)=i by omega,mul_comm]

private lemma geo (i : Ix) (k : ℕ) : form i (2^k)=geom (mu i) (other i) k := by
  have H := powers (first i.1 i.2) (second i.1 i.2) Nat.prime_two k
  rw [form]; simp only [pow_ne_zero k (by decide : (2:ℕ)≠0),ite_false]
  rw [H]; change geom _ _ k=_
  rcases i with ⟨b,j⟩
  cases b <;> simp [first,second,mu,other,natSq,chars,chi_two,geom_symm,show (2:ℂ)^2=4 by norm_num]

private noncomputable def projectSamples : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun f k := f (2^(k+2))-5*f (2^(k+1))+4*f (2^k)
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring
private lemma sample (i : Ix) (k : ℕ) :
    projectSamples (form i) k = mu i ^ (k+1)*(mu i-(5-other i)) := by
  change form i _-5*form i _+4*form i _=_
  rw [geo,geo,geo]; have H := geom_step (mu i) (other i) k
  have H' := geom_step (mu i) (other i) (k+1)
  rcases i with ⟨b,j⟩
  cases b <;> simp only [other,Bool.false_eq_true,ite_false,ite_true] at H H' ⊢ <;>
    first | linear_combination H'-4*H | linear_combination H'-H

private noncomputable def shiftSeq : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun f k := f (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private lemma independent : LinearIndependent ℂ form := by
  apply LinearIndependent.of_comp projectSamples
  apply Module.End.eigenvectors_linearIndependent' shiftSeq mu mu_inj
  intro i; constructor
  · rw [Module.End.mem_eigenspace_iff]; ext k
    change projectSamples (form i) (k+1)=mu i*projectSamples (form i) k
    rw [sample,sample,pow_succ]; ring
  · intro h; have H := congrFun h 0
    change projectSamples (form i) 0=0 at H; rw [sample] at H
    have hn : atTwo i.2 ≠ 0 := fun h => by have := sixth i.2; simp [h] at this
    rcases i with ⟨b,j⟩; cases b
    · have h0 : 4*atTwo j=5-1 := by simpa [mu,other,hn,sub_eq_zero] using H
      exact one_ne j (by linear_combination h0/4)
    · have h0 : atTwo j=5-4 := by simpa [mu,other,hn,sub_eq_zero] using H
      exact one_ne j (by linear_combination h0)


private noncomputable def diag := Matrix.diagonal (fun i : Ix => eigen i 2)
private noncomputable def characteristic : ℤ[X] := ((X-1)^6+4^6)*((X-4)^6+1)
private lemma splitpoly (c d : ℂ) (hd : d ≠ 0) :
    ∏ i : Fin 6, (X-C (c+d*atTwo i)) = (X-C c)^6+C (d^6) := by
  have inj : Function.Injective (fun i => c+d*atTwo i) := fun i j e =>
    distinct (mul_left_cancel₀ hd (add_left_cancel e))
  apply Eq.symm; apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
  · exact Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  · apply Polynomial.Monic.add_of_left (monic_X_sub_C c |>.pow 6); compute_degree!
  · apply Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C inj)
    intro i; apply dvd_iff_isRoot.mpr; simp [IsRoot,mul_pow,sixth]
  · rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    simp only [map_pow,card_univ,Fintype.card_fin]; compute_degree!

private noncomputable def character (j : Fin 6) : DirichletCharacter ℂ 13 where
  toFun x := chi j x.val
  map_one' := chi_one j
  map_mul' x y := by
    rw [←chi_mul]; change chi j (x*y).val=chi j (x.val*y.val)
    simp only [chi,ZMod.val_mul,Nat.mod_mod]
  map_nonunit' x hx := by
    have pr : Fact (Nat.Prime 13) := ⟨by decide⟩
    obtain rfl : x=0 := by by_contra h; exact hx (isUnit_iff_ne_zero.mpr h)
    rfl

private lemma all_chars (f : DirichletCharacter ℂ 13) (hf : f (-1) = -1) : ∃! j, f=character j := by
  have pow6 : f 2^6= -1 := by rw [←map_pow,show (2:ZMod 13)^6= -1 by decide,hf]
  have prod0 := congrArg (Polynomial.eval (f 2)) (splitpoly 0 1 one_ne_zero)
  simp only [eval_prod,eval_sub,eval_X,eval_C,eval_pow,eval_add,
    zero_add,one_mul,sub_zero,one_pow,pow6,neg_add_cancel] at prod0
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp prod0
  have eq : f 2=atTwo j := sub_eq_zero.mp hj
  refine ⟨j,?_,fun k hk => distinct ?_⟩
  · apply DFunLike.ext; intro x
    by_cases h : x=0
    · subst x; exact f.map_nonunit (by decide +kernel : ¬IsUnit (0:ZMod 13))
    have logspec : ∀ t : ZMod 13, t≠0 → 2^lg t=t := by decide +kernel
    calc f x = f (2^lg x) := congrArg f (logspec x h).symm
         _ = atTwo j^lg x := by rw [map_pow,eq]
         _ = character j x := by
           change _ = chi j x.val
           simp [chi, h, Nat.mod_eq_of_lt (ZMod.val_lt x)]; rfl
  · have hh := (congrArg (fun g : DirichletCharacter ℂ 13 => g 2) hk).symm
    exact (chi_two k).symm.trans (hh.trans eq)

private lemma poly : diag.charpoly=characteristic.map (Int.castRingHom ℂ) := by
  rw [diag,Matrix.charpoly_diagonal, Fintype.prod_prod_type]
  have G := splitpoly 1 4 (by norm_num)
  have H := splitpoly 4 1 one_ne_zero
  simp only [Fintype.prod_bool,eig2,ite_true,ite_false,Bool.false_eq_true]
  rw [mul_comm]; simpa [characteristic,map_ofNat] using congrArg₂ (·*·) G H

end ThirteenSpectrum

open ThirteenSpectrum in
/-- **Twelve Eisenstein eigenlines in weight three at level thirteen.**
The six odd characters of conductor thirteen are determined by their values t at two, the six
solutions of t⁶=−1. Pair each with the trivial character, in either order. The resulting twelve
normalized weight-three Eisenstein q-expansions are linearly independent. At a prime p the
Hecke eigenvalues are 1+p²χ(p) and χ(p)+p² for the two orders. At two all twelve eigenvalues
are distinct. The characteristic polynomial on their span is the product of (X−1)⁶+4⁶ and
(X−4)⁶+1. Its reduction modulo three is ((X−1)²+1)⁶; this is a polynomial identity, not a
claim of semisimplicity in characteristic three.

Source: William Stein, *Modular Forms: A Computational Approach*, [Theorems 5.8–5.10, p. 88](https://wstein.org/books/modform/stein-modform.pdf#page=102)
and [Exercise 5.4, p. 90](https://wstein.org/books/modform/stein-modform.pdf#page=104).
The exercise asks for the twelve Eisenstein series. The simple spectrum and the reduction of
its characteristic polynomial are derived here. -/
public theorem twelve_eisenstein_eigenlines_in_weight_three_at_level_thirteen :
    (∀ f : DirichletCharacter ℂ 13, f (-1) = -1 → ∃! j : Fin 6, ∀ n : ℕ, f n=chi j n) ∧
    (∀ j : Fin 6, ∃ f : DirichletCharacter ℂ 13, f (-1) = -1 ∧ ∀ n : ℕ, f n=chi j n) ∧
    LinearIndependent ℂ form ∧
    (∀ i (p n : ℕ), p.Prime → form i 1=1 ∧ form i p=eigen i p ∧
      form i (p*n)+(if p∣n then (p:ℂ)^2*chi i.2 p*form i (n/p) else 0)=eigen i p*form i n) ∧
    (∀ i, (atTwo i)^6= -1) ∧ (∀ j, eigen (false,j) 2=1+4*atTwo j ∧ eigen (true,j) 2=4+atTwo j) ∧
    Function.Injective (fun i => eigen i 2) ∧
    (Matrix.diagonal (fun i => eigen i 2)).charpoly =
      ((((X-1)^6+4^6)*((X-4)^6+1) : ℤ[X]).map (Int.castRingHom ℂ)) ∧
    ((((X-1)^6+4^6)*((X-4)^6+1) : ℤ[X]).map (Int.castRingHom (ZMod 3))) = ((X-1)^2+1)^6 := by
  have natval (j : Fin 6) (n : ℕ) : character j n=chi j n := by
    change chi j (n:ZMod 13).val=_; simp [chi,ZMod.val_natCast]
  refine ⟨?_,fun j => ⟨character j,chi_neg j,natval j⟩,independent,
    fun i p n hp => ⟨normed i,at_prime i hp,hecke_coeff i p n hp⟩,sixth,
    fun j => ⟨eig2 (false,j),eig2 (true,j)⟩,eig2_inj,poly,?_⟩
  · intro f hf; obtain ⟨j,h,uniq⟩ := all_chars f hf
    exact ⟨j,fun n => h ▸ natval j n,fun k h' => uniq k (by
      apply DFunLike.ext; intro x
      simpa using (h' x.val).trans (natval _ _).symm)⟩
  · simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,Polynomial.map_ofNat]
    have c : (4:(ZMod 3)[X])=1 := by
      simpa only [map_ofNat,map_one] using
        congrArg (C : ZMod 3 →+* (ZMod 3)[X]) (by decide : (4:ZMod 3)=1)
    let y := (X-1 : (ZMod 3)[X])^2
    have h : (y+1)^3=y^3+1 := by rw [add_pow_char,one_pow]
    simp only [c,one_pow,show (X-1 : (ZMod 3)[X])^6=y^3 by dsimp [y]; ring]
    change (y^3+1)*(y^3+1)=(y+1)^6
    rw [←h]; ring

end MetaMathlibExt
