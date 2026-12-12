/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletCharacter.PrimitiveEquiv
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open DirichletCharacter ArithmeticFunction Finset
private abbrev P (n : ℕ) := {χ : DirichletCharacter ℂ n // χ.IsPrimitive}
private def N (n : ℕ) := Nat.card (P n)
private def E (n : ℕ) := Nat.card {χ : P n // χ.1.Even}
private def O (n : ℕ) := Nat.card {χ : P n // χ.1.Odd}
private def D (n : ℕ) : ℤ := E n - O n
private def B (n : ℕ) : ℤ := (if n=1 then 1 else 0)+(if n=2 then 1 else 0)
private def partition (n : ℕ) (hn : n ≠ 0) : DirichletCharacter ℂ n ≃ Σ d : ↥n.divisors,P d.val :=
  (equivPrimitiveInducer n hn).trans
    { toFun := fun z ↦ ⟨⟨z.level,Nat.mem_divisors.mpr ⟨z.level_dvd,hn⟩⟩,⟨z.char,z.isPrimitive⟩⟩
      invFun := fun ⟨d,z⟩ ↦ ⟨d.val,(Nat.mem_divisors.mp d.property).1,z.val,z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
private lemma total (n : ℕ) (hn : 0 < n) : ∑ d∈n.divisors,N d=n.totient := by
  classical
  let parityLevelNZ : NeZero n := ⟨hn.ne'⟩
  let parityExponentNZ : NeZero (Monoid.exponent (ZMod n)ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have h := Nat.card_congr (partition n hn.ne')
  rw [card_eq_totient_of_hasEnoughRootsOfUnity,Nat.card_sigma] at h
  exact (Finset.sum_attach _ N).symm.trans h.symm
private lemma splitN (n : ℕ) (hn : 0 < n) : E n+O n=N n := by
  classical
  let paritySplitNZ : NeZero n := ⟨hn.ne'⟩
  have equiv : {x : P n // x.1.Odd} ≃ {x : P n // ¬x.1.Even} :=
    Equiv.subtypeEquivRight fun x ↦ ⟨fun h ↦ h.not_even,fun h ↦ x.1.even_or_odd.resolve_left h⟩
  rw [E,O,N,Nat.card_congr equiv,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
private lemma signed (n : ℕ) (hn : 0 < n) : ∑ d∈n.divisors,D d=B n := by
  classical
  let paritySignedNZ : NeZero n := ⟨hn.ne'⟩
  let paritySignedDiv (i : ↥n.divisors) : NeZero i.val := ⟨(Nat.pos_of_mem_divisors i.property).ne'⟩
  let paritySignedExponent : NeZero (Monoid.exponent (ZMod n)ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have negid (i : ↥n.divisors) (c : P i.val) : ((partition n hn.ne').symm ⟨i,c⟩) (-1)=c.1 (-1) := by
    change changeLevel _ c.1 _ = _
    simpa using changeLevel_eq_cast_of_dvd' c.1 (Nat.mem_divisors.mp i.2).1
      (by exact ⟨-1,0,by ring⟩ : IsCoprime (-1:ℤ) n)
  have diff (i : ↥n.divisors) : (D i.val:ℂ)=∑ c : P i.val,c.1 (-1) := by
    have z (c : P i.val) : c.1 (-1)=(if c.1.Even then 1 else 0)-(if c.1.Odd then 1 else 0) := by
      rcases c.1.even_or_odd with h|h
      · rw [show c.1 (-1)=1 from h]; simp [h,h.not_odd]
      · rw [show c.1 (-1)= -1 from h]; simp [h,h.not_even]
    simp_rw [z]; rw [Finset.sum_sub_distrib]
    simp [D,E,O,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_sum,← Finset.sum_attach]; conv_lhs => arg 2; ext i; rw [diff i]
  change (∑ i : ↥n.divisors, ∑ c : P i.val, c.1 (-1)) = _
  rw [← Fintype.sum_sigma']; simp_rw [← negid]
  trans ∑ χ : DirichletCharacter ℂ n, χ (-1)
  · exact (partition n hn.ne').symm.sum_comp (fun χ ↦ χ (-1))
  rw [sum_characters_eq]
  have minus : (-1:ZMod n)=1 ↔ n∣2 := by
    rw [← ZMod.natCast_eq_zero_iff]; change _ ↔ (2:ZMod n)=0
    constructor <;> intro h <;> linear_combination -h
  simp only [minus]; by_cases h : n∣2
  · have le := Nat.le_of_dvd (by decide : 0<2) h; interval_cases n <;> norm_num [B] at *
  · simp [h,B,show n≠1 by rintro rfl; simp at h,show n≠2 by rintro rfl; simp at h]
private lemma signFormula (n : ℕ) (hn : 0 < n) :
    D n = moebius n+(if 2∣n then moebius (n/2) else 0) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := D) (g := B)).mp signed n hn
  simp only [Int.cast_id] at h
  rw [← h,Nat.sum_divisorsAntidiagonal' (f := fun i j ↦ moebius i*B j)]
  simp only [B,mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Nat.one_mem_divisors.mpr hn.ne',ite_true,Nat.div_one,Nat.mem_divisors]
  simp [hn.ne']

private def phi : ArithmeticFunction ℤ := ⟨fun n ↦ n.totient, by simp⟩
private def A := moebius * phi
private lemma mult : A.IsMultiplicative := by
  apply isMultiplicative_moebius.mul
  exact ⟨by simp [phi],fun h ↦ by simp [phi,Nat.totient_mul h]⟩
private lemma number (n : ℕ) (hn : 0 < n) : A n=N n := by
  apply (sum_eq_iff_sum_mul_moebius_eq (f:=fun k ↦ (N k:ℤ)) (g:=fun k ↦ (k.totient:ℤ))).mp _ n hn
  intro k hk; exact_mod_cast total k hk
private lemma successive (p : ℕ) (hp : p.Prime) (j : ℕ) :
    N (p^(j+1))+(p^j).totient=(p^(j+1)).totient := by
  have B (k : ℕ) := total (p^k) (pow_pos hp.pos k)
  simp_rw [Nat.sum_divisors_prime_pow hp] at B
  have h := B (j+1); rw [sum_range_succ,B j,add_comm] at h; exact h
private lemma localCount (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    N (p^e)=(if e=1 then p-2 else p^(e-2)*(p-1)^2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'; cases j with
  | zero => have h := successive p hp 0; simp [Nat.totient_prime hp] at h; simp; omega
  | succ k =>
    have h := successive p hp (k+1); rw [Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hp] at h
    have hp1 := hp.one_lt
    change N (p^(k+1+1))=(if k+1+1=1 then _ else _)
    rw [ite_eq_right (by omega)]
    change N (p^(k+1+1))=p^k*(p-1)^2
    have t : p^(k+1)*(p-1)=p^k*(p-1)^2+p^k*(p-1) := by
      rw [pow_succ]; have t1 : p= (p-1)+1 := by omega
      nth_rw 2 [t1]; ring
    omega



private def localF (p e : ℕ) := if e=1 then p-2 else p^(e-2)*(p-1)^2
private def countF (n : ℕ) := ∏ p∈n.primeFactors,localF p (n.factorization p)
private lemma countEq (m : ℕ) (hm : 0 < m) : N m=countF m := by
  have h := mult.multiplicative_factorization A hm.ne'
  rw [number m hm] at h; unfold Finsupp.prod at h; rw [Nat.support_factorization] at h
  unfold countF
  apply Nat.cast_injective (R := ℤ); push_cast; rw [h]
  change _ = (∏ p∈m.primeFactors, (localF p (m.factorization p):ℤ))
  apply Finset.prod_congr rfl; intro p hp; have z := Nat.prime_of_mem_primeFactors hp
  change A (p^(m.factorization p)) = _
  rw [number _ (pow_pos z.pos _),localCount _ _ z
    (z.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp))]; rfl
private lemma zeroCount (n : ℕ) (hn : 0 < n) : countF n=0 ↔ n%4=2 := by
  classical
  have t := Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hn.ne'
  change (4 ∣ n ↔ 2 ≤ n.factorization 2) at t
  rw [countF,Finset.prod_eq_zero_iff]; constructor
  · rintro ⟨p,hp,e⟩; have pp := Nat.prime_of_mem_primeFactors hp; have ge := pp.two_le
    have pos := pp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_cases eq : n.factorization p=1
    · simp [localF,eq] at e
      have : p=2 := by omega
      subst p; have d := Nat.dvd_of_mem_primeFactors hp; omega
    · simp [localF,eq,pp.ne_zero,show p-1≠0 by omega] at e
  · intro h; have d : 2∣n := by omega
    have e := Nat.prime_two.factorization_pos_of_dvd hn.ne' d
    exact ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,hn.ne'⟩,
      by simp [localF,show n.factorization 2=1 by omega]⟩
private lemma smallCount (n : ℕ) (hn : 0 < n) (h : countF n = 1) : n ∣ 12 := by
  classical
  apply (Nat.factorization_le_iff_dvd hn.ne' (by decide : 12≠0)).mp
  intro p; by_cases hp : p∈n.primeFactors
  · have pp := Nat.prime_of_mem_primeFactors hp
    have pos := pp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    have one := (Finset.prod_eq_one_iff.mp h) p hp; have ge := pp.two_le
    by_cases e : n.factorization p=1
    · simp only [localF,e,ite_true] at one
      have : p=3 := by omega
      subst p; rw [e]; decide +kernel
    · rw [localF,ite_eq_right e] at one
      have pa := Nat.eq_one_of_dvd_one (show p^(n.factorization p-2) ∣ 1 from
        one ▸ dvd_mul_right (p^(n.factorization p-2)) ((p-1)^2))
      have pb := Nat.eq_one_of_dvd_one (show (p-1)^2 ∣ 1 from
        (dvd_mul_left ((p-1)^2) (p^(n.factorization p-2))).trans (dvd_of_eq one))
      have predEq : p-1=1 := by
        by_contra hn1; have lt : 1<p-1 := by omega
        have gt := one_lt_pow₀ lt (by decide : (2:ℕ)≠0); omega
      have : p=2 := by omega
      subst p
      have exp : n.factorization 2-2=0 := by
        by_contra h; exact (one_lt_pow₀ (by decide : 1<(2:ℕ)) h).ne' pa
      have : n.factorization 2=2 := by omega
      rw [this]; decide +kernel
  · have eq : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization (n := n) ▸ hp)
    rw [eq]; exact Nat.zero_le _

/-- **The exceptional conductors for even and odd primitive Dirichlet characters.**
The difference of the two counts is the Möbius function at the level, plus the Möbius function
at half the level when it is even. Neither parity occurs at twice an odd level. Otherwise the
even count vanishes precisely at three and four, and the odd count precisely at one and twelve.

Source: A. V. Sutherland, MIT 18.785, Fall 2021, Lecture 18, Corollary 18.16 and Example 18.18,
p. 5, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf#page=5>, and Lecture 22,
Example 22.11, p. 5, distinguish primitive inducers and parity. The signed enumeration and
exceptional lists are derived here; the total count is taken as known. -/
public theorem primitive_dirichlet_conductor_parity_exceptions (n : ℕ) (hn : 0 < n) :
    let e := Nat.card {χ : DirichletCharacter ℂ n // χ.IsPrimitive ∧ χ.Even}
    let o := Nat.card {χ : DirichletCharacter ℂ n // χ.IsPrimitive ∧ χ.Odd}
    (e:ℤ)-o=moebius n+(if 2∣n then moebius (n/2) else 0) ∧
      (e=0 ↔ n%4=2 ∨ n=3 ∨ n=4) ∧ (o=0 ↔ n%4=2 ∨ n=1 ∨ n=12) := by
  intro e o
  have bind (p q : DirichletCharacter ℂ n → Prop) :
      {c : DirichletCharacter ℂ n // p c ∧ q c} ≃ {x : {c // p c} // q x.1} :=
    { toFun := fun x ↦ ⟨⟨x.1,x.2.1⟩,x.2.2⟩,
      invFun := fun x ↦ ⟨x.1.1,x.1.2,x.2⟩,
      left_inv := fun _ ↦ rfl,right_inv := fun _ ↦ rfl }
  have ee : e=E n := Nat.card_congr (bind _ _); have oo : o=O n := Nat.card_congr (bind _ _)
  have sums := splitN n hn; rw [← ee,← oo,countEq _ hn] at sums
  have diff := signFormula n hn; change (E n:ℤ)-O n=_ at diff; rw [← ee,← oo] at diff
  refine ⟨diff,?_⟩
  by_cases z : n%4=2
  · have := (zeroCount n hn).mpr z; omega
  have nz := (zeroCount n hn).not.mpr z
  by_cases small : countF n = 1
  · have d := smallCount n hn small; have lim := Nat.le_of_dvd (by decide : 0<12) d
    rw [small] at sums
    have finiteSign : ∀ m : Fin 13, m.val≠0 → m.val∣12 → m.val%4≠2 →
        (moebius m.val+(if 2∣m.val then moebius (m.val/2) else 0) =
          (if m.val=3 ∨ m.val=4 then -1 else 1)) ∧
        (m.val=3 ∨ m.val=4 ∨ m.val=1 ∨ m.val=12) := by decide +kernel
    obtain ⟨eq,alts⟩ := finiteSign ⟨n,by omega⟩ hn.ne' d z
    change moebius n+_=(if n=3 ∨ n=4 then -1 else 1) at eq
    change n=3 ∨ n=4 ∨ n=1 ∨ n=12 at alts
    rw [eq] at diff; split_ifs at diff <;> omega
  · have lo := abs_moebius_le_one (n := n); have lo' := abs_moebius_le_one (n := n/2)
    by_cases ev : 2∣n
    · have four : 2^2 ∣ n := by omega
      have ns : ¬Squarefree n := fun hs ↦
        (by decide : ¬IsUnit (2:ℕ)) ((hs 2) (by simpa [pow_two] using four))
      rw [ite_eq_left ev,moebius_eq_zero_of_not_squarefree ns,zero_add] at diff
      have notSmall : n≠3 ∧ n≠4 ∧ n≠1 ∧ n≠12 := by
        refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> exact small (by decide +kernel)
      rw [abs_le] at lo'; omega
    · rw [ite_eq_right ev,add_zero] at diff; rw [abs_le] at lo
      have notSmall : n≠3 ∧ n≠4 ∧ n≠1 ∧ n≠12 := by
        refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> exact small (by decide +kernel)
      omega

end
end MetaMathlibExt
