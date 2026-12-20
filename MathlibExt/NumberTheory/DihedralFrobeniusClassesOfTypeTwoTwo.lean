/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-! # Two distinct quartic Frobenius classes with two quadratic factors -/

namespace MetaMathlibExt
open NumberField Ideal Polynomial Equiv
open scoped NumberField Pointwise
private lemma fixed {p : ℕ} [Fact p.Prime] {T : Type*} [Field T] (j : ZMod p →+* T) (a : T) :
    a^p=a ↔ a∈j.range := by
  let F : (ZMod p)[X] := X^p-X
  have sp : F.Splits := by simpa [F] using FiniteField.splits_X_pow_card_sub_X (K:=ZMod p) p
  have nz : F≠0 := X_pow_sub_X_ne_zero (Fact.out : Nat.Prime p).one_lt
  constructor
  · intro H; apply sp.mem_range_of_isRoot nz
    simpa [F,Polynomial.IsRoot] using sub_eq_zero.mpr H
  · rintro ⟨b,rfl⟩; rw [← map_pow,ZMod.pow_card]
private lemma fourRoots {R : Type*} [CommRing R] [IsDomain R] (a b w : R)
    (A : a ^ 4 = b ^ 4) (W : w ^ 2 = -1) : a=b ∨ a=w*b ∨ a= -b ∨ a= -(w*b) := by
  have z : (a^2)^2=(b^2)^2 := by simpa [← pow_mul] using A
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp z with H|H
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with Q|Q
    · exact Or.inl Q
    · exact Or.inr (Or.inr (Or.inl Q))
  · have T : a^2=(w*b)^2 := by rw [mul_pow,W,neg_one_mul,H]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp T with Q|Q
    · exact Or.inr (Or.inl Q)
    · exact Or.inr (Or.inr (Or.inr Q))
private abbrev roots4 {R : Type*} [CommRing R] (a w : R) : Fin 4 → R := ![a,w*a,-a,-(w*a)]
private lemma inj4 {R : Type*} [Field R] (a w : R) (a0 : a ≠ 0) (W : w ^ 2 = -1)
    (N : (-1 : R) ≠ 1) : Function.Injective (roots4 a w) := by
  have n2 : (2:R)≠0 := by intro H; apply N; linear_combination -H
  have w0 : w≠0 := by intro H; rw [H] at W; simp at W
  have w1 : w≠1 := by intro H; rw [H,one_pow] at W; exact N W.symm
  have wn : w≠ -1 := by intro H; rw [H] at W; norm_num at W; exact N W.symm
  have aN : a≠ -a := by intro H; apply mul_ne_zero n2 a0; linear_combination H
  have waN : w*a≠ -(w*a) := by
    intro H; apply mul_ne_zero n2 (mul_ne_zero w0 a0); linear_combination H
  have diff : a≠w*a := by
    intro H; apply w1; exact mul_right_cancel₀ a0 (H.symm.trans (one_mul a).symm)
  have dn : a≠ -(w*a) := by intro H; apply wn; apply mul_right_cancel₀ a0; linear_combination H
  have rev : w*a≠ -a := fun h ↦ dn (by linear_combination h)
  intro i j; fin_cases i <;> fin_cases j <;>
    simp_all [roots4,aN.symm,waN.symm,dn.symm,rev.symm,diff.symm]
private abbrev rot : Equiv.Perm (Fin 4) := ([0,1,2,3] : List (Fin 4)).formPerm
private abbrev refl := Equiv.swap (1:Fin 4) 3
private lemma chart {p : ℕ} [Fact p.Prime] (odd : p ≠ 2) {T : Type*} [Field T]
    (j : ZMod p →+* T) (a w : T) (A : a ^ 4 = 2) (W : w ^ 2 = -1) (k : Fin 4)
    (F : a ^ p = roots4 a w k) :
    w^p=(if p%4=1 then w else -w) ∧
    (p%8=1 → (k=0 ↔ ∃ b : ZMod p, b^4=2) ∧ (k=0 ∨ k=2)) ∧
    (p%8=3 ∨ p%8=5 → k=1 ∨ k=3) ∧ (p%8=7 → k=0 ∨ k=2) := by
  have op := (Nat.Prime.eq_two_or_odd (Fact.out : Nat.Prime p)).resolve_left odd
  let _ : Fact (2 < p) := ⟨lt_of_le_of_ne (Fact.out : Nat.Prime p).two_le odd.symm⟩
  have n : (-1:T)≠1 := by
    simpa only [← j.injective.ne_iff,map_neg,map_one] using (ZMod.neg_one_ne_one (n:=p))
  have a0 : a≠0 := by
    intro h; rw [h] at A; norm_num at A; apply n; linear_combination A
  have w4 : w^4=1 := by linear_combination (w^2-1)*W
  have wp : w^p=(if p%4=1 then w else -w) := by
    rw [← Nat.mod_add_div p 4,pow_add,pow_mul,w4,one_pow,mul_one]
    have cases : p%4=1 ∨ p%4=3 := by omega
    rcases cases with h|h <;> simp [h,show w^3= -w by linear_combination w*W]
  have quad := legendreSym.eq_pow p 2
  rw [legendreSym.at_two odd,ZMod.χ₈_nat_eq_if_mod_eight] at quad
  have two := congrArg j quad; simp only [map_pow,map_intCast,Int.cast_ofNat,map_ofNat] at two
  have hpow : (a^p)^2=2^(p/2)*a^2 := by
    rw [← pow_mul,show p*2=4*(p/2)+2 by omega,pow_add,pow_mul,A]
  have par : (k=0 ∨ k=2) ↔ (p%8=1 ∨ p%8=7) := by
    have ij : ∀ k : Fin 4, (roots4 a w k)^2=if k=0 ∨ k=2 then a^2 else -(a^2) := by
      intro l; fin_cases l <;> simp [roots4,mul_pow,W]
    rw [F,ij] at hpow
    have nn : a^2≠ -(a^2) := fun H ↦
      n (by apply mul_right_cancel₀ (pow_ne_zero 2 a0); simpa using H.symm)
    by_cases q : p%8=1 ∨ p%8=7 <;> simp [q,show p%2≠0 by omega] at two <;>
      by_cases v : k=0 ∨ k=2 <;> simp_all
  refine ⟨wp,fun q ↦ ⟨?_,par.mpr (Or.inl q)⟩,?_,fun q ↦ par.mpr (Or.inr q)⟩
  · have wi : w^p=w := by simpa [show p%4=1 by omega] using wp
    constructor
    · intro h; rw [h] at F; obtain ⟨b,B⟩ := (fixed j a).mp F
      exact ⟨b,j.injective (by rw [map_pow,B,A,map_ofNat])⟩
    · rintro ⟨b,B⟩; have ba : (j b)^4=a^4 := by rw [← map_pow,B,map_ofNat,A]
      have J := (fixed j (j b)).mpr ⟨_,rfl⟩; have op' := Nat.odd_iff.mpr op
      have ap : a^p=a := by
        rcases fourRoots (j b) a w ba W with h|h|h|h <;> rw [h] at J
        · exact J
        · rwa [mul_pow,wi,mul_right_inj' (by intro z; rw [z] at W; simp at W)] at J
        · simpa [op'.neg_pow] using J
        · rw [op'.neg_pow,mul_pow,wi,neg_inj,
            mul_right_inj' (by intro z; rw [z] at W; simp at W)] at J
          exact J
      exact inj4 a w a0 W n (F.symm.trans ap : roots4 a w k=roots4 a w 0)
  · intro q; have h : ¬(k=0 ∨ k=2) := fun h ↦ (by omega : ¬(p%8=1 ∨ p%8=7)) (par.mp h)
    fin_cases k <;> simp_all

private lemma word {K : Type*} [Field K] [NumberField K] (a w : 𝓞 K) (W : w ^ 2 = -1)
    (r s : K ≃ₐ[ℚ] K) (R : r • a = w * a) (I : r • w = w) (S : s • a = a) (J : s • w = -w)
    (k : Fin 4) (b : Bool) :
    let g := r^k.val*(if b then s else 1)
    g • w=(if b then -w else w) ∧ (∀ l, g • roots4 a w l=
      roots4 a w ((rot^k.val*(if b then refl else 1)) l)) := by
  have L : w*(w*a)= -a := by linear_combination a*W
  cases b <;> fin_cases k <;> constructor
  all_goals try (intro l; fin_cases l)
  all_goals norm_num [rot,refl,roots4,pow_succ,mul_smul,smul_mul',R,I,S,J,L,smul_neg]
  all_goals rfl
private lemma determine {K : Type*} [Field K] [NumberField K] (a w : 𝓞 K)
    (E : Algebra.adjoin ℚ {(a : K), (w : K)} = ⊤) {g h : K ≃ₐ[ℚ] K}
    (A : g • a = h • a) (W : g • w = h • w) : g=h := by
  suffices H : g.toAlgHom=h.toAlgHom from AlgEquiv.ext fun z ↦ DFunLike.congr_fun H z
  apply AlgHom.ext_of_adjoin_eq_top E; rintro _ (rfl|z)
  · exact congrArg (fun x : 𝓞 K ↦ (x:K)) A
  · obtain rfl := Set.mem_singleton_iff.mp z; exact congrArg (fun x : 𝓞 K ↦ (x:K)) W

private lemma patterns : (rot*refl).cycleType={2,2} ∧ (rot^3*refl).cycleType={2,2} ∧
    (rot^2).cycleType={2,2} := by
  have D (a b c d : Fin 4) (h : [a,b,c,d].Nodup) := Perm.cycleType_swap_mul_swap_of_nodup h
  refine ⟨?_,?_,?_⟩
  · rw [show rot*refl=swap (0:Fin 4) 1*swap 2 3 by decide +kernel]; exact D _ _ _ _ (by decide)
  · rw [show rot^3*refl=swap (0:Fin 4) 3*swap 1 2 by decide +kernel]; exact D _ _ _ _ (by decide)
  · rw [show rot^2=swap (0:Fin 4) 2*swap 1 3 by decide +kernel]; exact D _ _ _ _ (by decide)
private lemma noFourth : ¬∃ b : ZMod 17, b^4=2 := by decide

open Classical in
/-- **Frobenius elements in the fourth-root-of-two field, with two classes of type $(2,2)$.**
Let $K$ be a Galois number field generated over $\mathbb Q$ by integers $t$ and $i$ with $t^4=2$
and $i^2=-1$, and let $r,s$ be $\mathbb Q$-automorphisms of $K$ with $r(t)=it$, $r(i)=i$, $s(t)=t$
and $s(i)=-i$. Let $p$ be an odd prime and $Q$ a maximal ideal of the ring of integers of $K$ lying
over $p$. Then an arithmetic Frobenius element at $Q$ exists. For every such element $g$ there is
$k\in\{0,1,2,3\}$ such that $g=r^k$ if $p\equiv1\pmod 4$ and $g=r^ks$ otherwise, and $g$ sends
the root in position $j$ of $(t,it,-t,-it)$ (positions $0,1,2,3$) to the root in position
$\pi(j)$, where $\pi=c^k$, respectively $\pi=c^k\circ(1\;3)$, and $c$ is the $4$-cycle
$0\mapsto1\mapsto2\mapsto3\mapsto0$. Moreover: if $p\equiv1\pmod 8$ then $k\in\{0,2\}$, and
$k=0$ if and only if $2$ is a fourth power modulo $p$; if $p\equiv3$ or $5\pmod 8$ then
$k\in\{1,3\}$; if $p\equiv7\pmod 8$ then $k\in\{0,2\}$. For $p=3$, $g$ is $rs$ or $r^3s$, and
for $p=17$, $g=r^2$; in both cases $\pi$ has cycle type $(2,2)$.

Source: K. Conrad, [*Galois groups as permutation groups*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisaspermgp.pdf),
Examples 2.1 and 2.3, pp. 1–2, Tables 1–2, for this action; [*Galois groups over ℚ and factorizations mod p*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/galois-Q-factor-mod-p.pdf),
Theorem 1, p. 1. The Frobenius table for odd primes and the comparison are derived here. -/
public theorem the_two_frobenius_classes_of_type_two_two_in_the_fourth_root_of_two_splitting_field
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (a w : 𝓞 K) (A : a ^ 4 = 2)
    (W : w ^ 2 = -1) (E : Algebra.adjoin ℚ {(a : K), (w : K)} = ⊤) (r s : K ≃ₐ[ℚ] K)
    (R : r • a = w * a) (I : r • w = w) (S : s • a = a) (J : s • w = -w)
    (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) (Q : Ideal (𝓞 K)) [Q.IsMaximal]
    [Q.LiesOver (span {(p:ℤ)})] :
    (∃ g : K ≃ₐ[ℚ] K, IsArithFrobAt ℤ g Q) ∧ ∀ g : K ≃ₐ[ℚ] K, IsArithFrobAt ℤ g Q →
      ∃ k : Fin 4, let rev := decide (p%4≠1); let τ := r^k.val*(if rev then s else 1)
        let v : Fin 4 → 𝓞 K := ![a,w*a,-a,-(w*a)]
        let π := (([0,1,2,3]:List (Fin 4)).formPerm)^k.val*(if rev then swap (1:Fin 4) 3 else 1)
        g=τ ∧ (∀ j, g • v j=v (π j)) ∧
        (p%8=1 → (k=0 ↔ ∃ b : ZMod p, b^4=2) ∧ (k=0 ∨ k=2)) ∧
        (p%8=3 ∨ p%8=5 → k=1 ∨ k=3) ∧ (p%8=7 → k=0 ∨ k=2) ∧
        (p=3 → (g=r*s ∨ g=r^3*s) ∧ π.cycleType={2,2}) ∧ (p=17 → g=r^2 ∧ π.cycleType={2,2}) := by
  classical
  let G := K ≃ₐ[ℚ] K; let _ := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 K) ℚ K
  let P := span {(p:ℤ)}; have lying :=  Q.over_def P
  have nz : Q ≠ ⊥ := by
    have hp := Ideal.map_le_of_le_comap lying.le
    intro h; rw [h] at hp; simp [P,Ideal.map_span,NeZero.ne p] at hp
  let _ := Ideal.Quotient.field Q
  let T := 𝓞 K ⧸ Q; let f := Ideal.Quotient.mk Q
  let m : ZMod p →+* T :=
    (algebraMap (ℤ ⧸ P) T).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  have card : Nat.card (ℤ ⧸ Q.under ℤ)=p := by
    rw [← lying,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,Nat.card_zmod]
  refine ⟨IsArithFrobAt.exists_of_isInvariant ℤ G Q,?_⟩; intro g F
  let γ := MulSemiringAction.toRingHom G (𝓞 K) g
  have red (x : 𝓞 K) : f (γ x)=(f x)^p := by
    rw [← map_pow,Ideal.Quotient.eq,← card]; exact F x
  have ga : (γ a)^4=a^4 := by rw [← map_pow,A,map_ofNat]
  have gw : (γ w)^2=w^2 := by rw [← map_pow,W,map_neg,map_one]
  have kx : ∃ k : Fin 4, γ a=roots4 a w k := by
    rcases fourRoots (γ a) a w ga W with u|u|u|u
    exacts [⟨0,u⟩,⟨1,u⟩,⟨2,u⟩,⟨3,u⟩]
  obtain ⟨k,ka⟩ := kx
  have fa : (f a)^4=2 := by rw [← map_pow,A,map_ofNat]
  have fw : (f w)^2= -1 := by rw [← map_pow,W,map_neg,map_one]
  have Fk : (f a)^p=roots4 (f a) (f w) k := by
    rw [← red,ka]; fin_cases k <;> simp [roots4]
  obtain ⟨wp,H,H35,H7⟩ := chart odd m (f a) (f w) fa fw k Fk
  let rev := decide (p%4≠1); let g' := r^k.val*(if rev then s else 1)
  have V := word a w W r s R I S J k rev
  have m2 : (-1:T)≠1 := by
    let _ : Fact (2<p) := ⟨lt_of_le_of_ne (Fact.out : Nat.Prime p).two_le odd.symm⟩
    simpa only [← m.injective.ne_iff,map_neg,map_one] using (ZMod.neg_one_ne_one (n:=p))
  have nn : f w≠ -(f w) := by
    intro h; have wn : f w≠0 := by intro z; rw [z] at fw; simp at fw
    exact m2 (mul_right_cancel₀ wn (by linear_combination -h))
  have gw' : γ w=(if rev then -w else w) := by
    have h := (red w).trans wp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp gw with z|z
    · rw [z] at h; by_cases c : p%4=1
      · simpa [rev,c] using z
      · exact (nn (by simpa [c] using h)).elim
    · rw [z,map_neg] at h; by_cases c : p%4=1
      · exact (nn (by simpa [c] using h.symm)).elim
      · simpa [rev,c] using z
  have eq : g=g' := by
    apply determine a w E _ (gw'.trans V.1.symm)
    have V0 := V.2 0; change g • a=g' • a
    apply ka.trans; rw [← show roots4 a w 0=a from rfl,V0]
    congr 1
    exact ((show ∀ k : Fin 4, ∀ b : Bool, (rot^k.val*(if b then refl else 1)) 0=k by
      decide +kernel) k rev).symm
  refine ⟨k,eq,by rw [eq]; exact V.2,H,H35,H7,?_,?_⟩
  · rintro rfl; have L := H35 (Or.inl rfl); rcases L with q|q <;> subst k
    · exact ⟨Or.inl (by simpa [g',rev] using eq),by simpa [rot,refl] using patterns.1⟩
    · exact ⟨Or.inr (by simpa [g',rev] using eq),by simpa [rot,refl] using patterns.2.1⟩
  · rintro rfl; have h := H (by decide); have ne := noFourth
    have q := h.2.resolve_left (fun eq ↦ ne (h.1.mp eq)); subst k
    exact ⟨by simpa [g',rev] using eq,by simpa [rot] using patterns.2.2⟩

/-- **An automorphism fixing $\sqrt{-1}$ is not conjugate to one negating it.**
Let $K$ be a number field containing $w$ with $w^2=-1$, and let $r,s$ be $\mathbb Q$-automorphisms
of $K$ with $r(w)=w$ and $s(w)=-w$. Then $r^2$ is conjugate neither to $rs$ nor to $r^3s$ in the
group of $\mathbb Q$-automorphisms of $K$. In the splitting field of $X^4-2$, with $r$ and $s$ as
in the theorem on Frobenius elements, this says that the half-turn $r^2$ is not conjugate to
either odd reflection.

Source: K. Conrad, [*Galois groups as permutation groups*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisaspermgp.pdf),
Examples 2.1 and 2.3, pp. 1–2. The nonconjugacy test is derived here from the given action. -/
public theorem the_half_turn_and_odd_reflections_are_not_galois_conjugate
    {K : Type*} [Field K] [NumberField K] (w : K) (W : w ^ 2 = -1) (r s : K ≃ₐ[ℚ] K)
    (R : r w = w) (S : s w = -w) : ¬IsConj (r^2) (r*s) ∧ ¬IsConj (r^2) (r^3*s) := by
  have key (g h : K ≃ₐ[ℚ] K) (G : g w=w) (H : h w= -w) : ¬IsConj g h := by
    intro C; obtain ⟨c,C⟩ := isConj_iff.mp C
    have eq : h (c w)=c (g w) := by rw [← C]; simp [AlgEquiv.mul_apply]
    have U : (c w)^2=w^2 := by rw [← map_pow,W,map_neg,map_one]
    have ne : w≠ -w := by
      intro h; have : w=0 := (mul_eq_zero.mp (show 2*w=0 by linear_combination h)).resolve_left
        (by norm_num); rw [this] at W; norm_num at W
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp U with q|q <;> rw [G,q] at eq
    · exact ne (eq.symm.trans H)
    · rw [map_neg,H,neg_neg] at eq; exact ne eq
  constructor <;> apply key <;> simp [pow_succ,AlgEquiv.mul_apply,R,S]

end MetaMathlibExt
