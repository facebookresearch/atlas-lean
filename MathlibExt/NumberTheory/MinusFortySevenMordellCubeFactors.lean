/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

namespace MetaMathlibExt
open QuadraticAlgebra Ideal
noncomputable section
/-- The integral quadratic model on the generator with polynomial $X^2-X+12$. -/
public abbrev clarkMinus47Order := QuadraticAlgebra ℤ (-12) 1
private abbrev O := clarkMinus47Order
private abbrev w : O := ⟨0,1⟩
/-- The chosen square root of minus forty-seven in the maximal order. -/
public def clarkRoot47 : clarkMinus47Order := ⟨-1,2⟩
/-- The two dyadic primes arise from the even and odd roots of the defining polynomial. -/
public def clarkDyadic47 (odd : Bool) : Ideal clarkMinus47Order :=
  Ideal.span {(2:O)^1,w-(((if odd then -27 else 28) : ℤ) : O)}

private def J (r : ℤ) (k : ℕ) : Ideal O := span {(2:O)^k,w-r}
private def ev (r : ℤ) (k : ℕ) (h : (2 : ℤ) ^ k ∣ r * r - r + 12) : O →+* ZMod (2^k) :=
  (QuadraticAlgebra.lift ⟨(r : ZMod (2^k)),by
    have e : ((r * r - r + 12 : ℤ) : ZMod (2^k))=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by exact_mod_cast h)
    push_cast at e
    simp only [zsmul_eq_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_one,mul_one,one_mul]
    linear_combination e⟩).toRingHom

private lemma jker (r : ℤ) (k : ℕ) (h : (2 : ℤ) ^ k ∣ r * r - r + 12) :
    J r k = RingHom.ker (ev r k h) := by
  apply le_antisymm
  · apply span_le.mpr; intro x hx
    rcases hx with (rfl|hx)
    · change ev r k h _ = 0; rw [map_pow,map_ofNat]; exact_mod_cast ZMod.natCast_self (2^k)
    obtain rfl := Set.mem_singleton_iff.mp hx
    change ev r k h _=0; rw [map_sub,map_intCast]
    change (0:ℤ) • (1:ZMod (2^k)) + (1:ℤ) • (r:ZMod (2^k)) - r=0
    simp
  · intro z hz
    change z.re • (1:ZMod (2^k)) + z.im • (r:ZMod (2^k))=0 at hz
    have hz' : ((z.re+z.im*r:ℤ):ZMod (2^k))=0 := by simpa [zsmul_eq_mul] using hz
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz'
    have x : z = (c:O)*2^k+(z.im:O)*(w-r) := by
      rw [show (2:O)^k = ((2^k : ℤ) : O) by push_cast; rfl]
      ext <;> simp only [re_add,im_add,re_mul,im_mul,re_sub,im_sub,re_intCast,im_intCast,
        Int.cast_id]
      · push_cast at hc; linear_combination hc
      · ring
    rw [x]; apply Ideal.add_mem <;> apply Ideal.mul_mem_left <;> apply Ideal.subset_span <;> simp

set_option maxHeartbeats 650000 in
-- Expand the four products of the two generators of each ideal.
private lemma jpowers (r : ℤ) (k : ℕ) (h : (2 : ℤ) ^ k ∣ r * r - r + 12) :
    (J r 1)^k = J r k := by
  induction k with
  | zero =>
    rw [pow_zero,J,pow_zero,Ideal.one_eq_top,eq_comm,Ideal.eq_top_iff_one]
    exact subset_span (by simp)
  | succ n ih =>
    have hh : (2:ℤ)^n ∣ r * r - r + 12 := (pow_dvd_pow 2 (Nat.le_succ n)).trans h
    rw [pow_succ,ih hh]; let t : O := w-r
    have a : (2:O)^n ∈ J r n := subset_span (by simp)
    have b : t ∈ J r n := subset_span (by simp [t])
    have a1 : (2:O) ∈ J r 1 := by unfold J; rw [pow_one]; exact subset_span (by simp)
    have b1 : t ∈ J r 1 := subset_span (by simp [t])
    have p2 : (2:O)^(n+1) ∈ J r n*J r 1 := by rw [pow_succ]; exact Ideal.mul_mem_mul a a1
    have pt : t∈J r n*J r 1 := by
      obtain ⟨q,hq⟩ := h
      have eq : t=(t*t)+(r:O)*(t*2)+(q:O)*2^(n+1) := by
        have root : w*w=w-12 := by decide +kernel
        have cast := congrArg (Int.cast : ℤ → O) hq; push_cast at cast
        dsimp [t]; linear_combination -root + cast
      rw [eq]; exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_mul b b1)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul b a1))) (Ideal.mul_mem_left _ _ p2)
    apply le_antisymm
    · rw [J,J,Ideal.span_pair_mul_span_pair,jker r _ h]; apply span_le.mpr
      intro z hz; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · change ev _ _ h _=0; rw [← pow_add,map_pow,map_ofNat]
        exact_mod_cast ZMod.natCast_self (2^(n+1))
      all_goals change ev _ _ h _=0; rw [map_mul]; have et : ev r (n+1) h (w-r)=0 := by
                    change ((0:ℤ)-r) • (1:ZMod (2^(n+1))) + ((1:ℤ)-0) • (r:ZMod (2^(n+1)))=0
                    simp [zsmul_eq_mul]
                simp [et]
    · apply span_le.mpr; intro z hz
      rcases hz with rfl|hz
      · exact p2
      · obtain rfl := Set.mem_singleton_iff.mp hz; exact pt

private lemma parity (odd : Bool) : clarkDyadic47 odd = J (if odd then -27 else 28) 1 := rfl

/-- Exact exponent specified by membership in the kth, but not the next, ideal power. -/
public def clarkExactPower (I : Ideal clarkMinus47Order) (z : clarkMinus47Order) (k : ℕ) : Prop :=
  z ∈ I^k ∧ z ∉ I^(k+1)

private lemma test (odd : Bool) (z : O) (k : ℕ) (hk : k < 7) :
    clarkExactPower (clarkDyadic47 odd) z k ↔
      let r : ℤ := if odd then -27 else 28
      2^k ∣ z.re+z.im*r ∧ ¬2^(k+1) ∣ z.re+z.im*r := by
  let r : ℤ := if odd then -27 else 28
  have H (i : ℕ) (hi : i≤8) : (2:ℤ)^i ∣ r * r - r + 12 := by
    apply (pow_dvd_pow 2 hi).trans; cases odd <;> decide +kernel
  have aux (i : ℕ) (hi : i≤8) : z∈clarkDyadic47 odd ^ i ↔ (2:ℤ)^i ∣ z.re+z.im*r := by
    rw [parity,jpowers r i (H _ hi),jker r i (H _ hi)]
    change z.re • (1:ZMod (2^i))+z.im • (r:ZMod (2^i))=0 ↔ _
    simpa [zsmul_eq_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re+z.im*r) (2^i))
  exact and_congr (aux k (by omega)) (not_congr (aux (k+1) (by omega)))

private lemma maxOrder :
    IsIntegralClosure O ℤ (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) ((1 : ℤ) : ℚ)) := by
  apply QuadraticAlgebra.Int.isIntegralClosure_iff.mpr
  rw [show QuadraticAlgebra.discr (-12:ℤ) 1 = -47 by norm_num [QuadraticAlgebra.discr_def]]
  apply Int.isFundamentalDiscr_iff_squarefree.mpr; left
  exact ⟨by decide,Int.squarefree_natAbs.mp (by exact (by decide : Nat.Prime 47).squarefree)⟩

private lemma splitPrime (o : Bool) : (clarkDyadic47 o).IsPrime := by
  rw [parity,jker _ _ (by cases o <;> decide)]
  change (RingHom.ker (ev _ 1 _)).IsPrime
  let m : NeZero (2^1) := ⟨by decide⟩
  let p : Fact (Nat.Prime (2^1)) := ⟨by decide⟩
  exact RingHom.ker_isPrime _

private lemma gens (o : Bool) : clarkDyadic47 o = span {(2:O),if o then w-1 else w} := by
  cases o
  · change span {(2:O)^1,w-((28:ℤ):O)} = span {2,w}
    rw [pow_one]; convert Ideal.span_pair_add_left_mul (x := (2:O)) (y := w) (z := -14) using 2
    push_cast; ring
  · change span {(2:O)^1,w-((-27:ℤ):O)} = span {2,w-1}
    rw [pow_one]; convert Ideal.span_pair_add_left_mul (x := (2:O)) (y := w-1) (z := 14) using 2
    push_cast; ring

private lemma maximal (o : Bool) : (clarkDyadic47 o).IsMaximal := by
  rw [parity,jker _ _ (by cases o <;> decide)]
  let p : Fact (Nat.Prime (2^1)) := ⟨by decide⟩
  apply RingHom.ker_isMaximal_of_surjective
  intro x; refine ⟨(x.val:O),?_⟩; rw [map_natCast,ZMod.natCast_zmod_val]

private lemma above (I : Ideal O) (hI : I.IsPrime) (h2 : (2 : O) ∈ I) :
    I=clarkDyadic47 false ∨ I=clarkDyadic47 true := by
  have wprod : w*(w-1) ∈ I := by
    rw [show w*(w-1)=(-6:O)*2 by decide]; exact Ideal.mul_mem_left _ _ h2
  rcases hI.mem_or_mem wprod with hw|hw
  · left; symm; apply (maximal false).eq_of_le hI.ne_top
    rw [gens]; apply span_le.mpr; intro x hx
    rcases hx with rfl|hx
    · exact h2
    · obtain rfl := Set.mem_singleton_iff.mp hx; exact hw
  · right; symm; apply (maximal true).eq_of_le hI.ne_top
    rw [gens]; apply span_le.mpr; intro x hx
    rcases hx with rfl|hx
    · exact h2
    · obtain rfl := Set.mem_singleton_iff.mp hx; exact hw

private def plus (y : ℤ) : O := y + clarkRoot47
private def minus (y : ℤ) : O := y - clarkRoot47

private lemma bez (y : ℤ) (g : O) (a b : ℤ)
    (hp : g ∣ plus y) (hn : g ∣ minus y)
    (e : g = (a : O) * (plus y + minus y) + (b : O) * (minus y * plus y)) :
    span {plus y,minus y} = span {g} := by
  apply le_antisymm
  · apply span_le.mpr; intro z hz; change z ∈ Ideal.span {g}; rw [mem_span_singleton]
    rcases hz with rfl|hz
    · exact hp
    · obtain rfl := Set.mem_singleton_iff.mp hz; exact hn
  · apply Ideal.span_le.mpr; rintro _ (rfl : _ = g)
    have hm : plus y ∈ span ({plus y,minus y} : Set O) := subset_span (by simp)
    have hn' : minus y ∈ span ({plus y,minus y} : Set O) := subset_span (by simp)
    rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.add_mem _ hm hn'))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hm))

private lemma cube_test (y : ℤ) (h : ∀ z : ZMod 8, z^3 ≠ (y:ZMod 8) + 1) :
    ¬ ∃ z : O, z^3=plus y := by
  rintro ⟨z,hz⟩
  let f := ev (-27) 3 (by decide)
  have h1 := congrArg f hz
  rw [map_pow] at h1
  apply h (f z); refine h1.trans ?_
  unfold plus; rw [map_add,map_intCast]; congr 1

/-- **The dyadic cube factors in three Mordell solutions of constant minus forty-seven.**
For the solutions $(6,13)$, $(12,41)$, $(63,500)$ of $y^2=x^3-47$, consider $y+\sqrt{-47}$ in
$\mathbb Z[(1+\sqrt{-47})/2]$, the ring of integers. At its even and odd dyadic primes the
positive-ordinate factors have exact powers (2,1), (5,1) and (0,0); conjugation interchanges the
pairs. The first two are not cubes; the last one is.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction*, Ch. 6 §4, p. 87, <https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=87>, example following the list of Mordell constants. The three solutions are printed; the local powers, common ideals and explicit cube are derived. The class number $5$ of $\mathbb Q(\sqrt{-47})$ is taken as known. -/
public theorem minus_forty_seven_mordell_cube_factors :
    IsIntegralClosure clarkMinus47Order ℤ (QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) ((1 : ℤ) : ℚ)) ∧
    (∀ I : Ideal clarkMinus47Order, I.IsPrime → (2:clarkMinus47Order)∈I →
      I=clarkDyadic47 false ∨ I=clarkDyadic47 true) ∧
    (∀ o, (clarkDyadic47 o).IsPrime) ∧ clarkDyadic47 false ≠ clarkDyadic47 true ∧
    (∀ t ∈ ([(6,13,2,1),(12,41,5,1),(63,500,0,0)] : List (ℤ × ℤ × ℕ × ℕ)),
      let (x,y,i,j) := t
      y^2+47=x^3 ∧ clarkExactPower (clarkDyadic47 false) (y+clarkRoot47) i ∧
      clarkExactPower (clarkDyadic47 true) (y+clarkRoot47) j ∧
      clarkExactPower (clarkDyadic47 false) (y-clarkRoot47) j ∧
      clarkExactPower (clarkDyadic47 true) (y-clarkRoot47) i) ∧
    Ideal.span {13+clarkRoot47,13-clarkRoot47}=Ideal.span {(2:clarkMinus47Order)} ∧
    Ideal.span {41+clarkRoot47,41-clarkRoot47}=Ideal.span {(2:clarkMinus47Order)} ∧
    Ideal.span {500+clarkRoot47,500-clarkRoot47}=⊤ ∧
    (¬∃ z : clarkMinus47Order, z^3=13+clarkRoot47) ∧
    (¬∃ z : clarkMinus47Order, z^3=41+clarkRoot47) ∧
    500+clarkRoot47=(-4+clarkRoot47)^3 := by
  refine ⟨maxOrder,above,splitPrime,?_,?_,?_,?_,?_,cube_test 13 (by decide),
    cube_test 41 (by decide),by decide⟩
  · intro h
    have a : w ∈ clarkDyadic47 false := by
      rw [parity,jker _ _ (by decide)]; change ev 28 1 _ w=0; decide +kernel
    rw [h,parity,jker _ _ (by decide)] at a; exact (by decide : ¬ (ev (-27) 1 (by decide) w=0)) a
  · intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> dsimp only <;> refine ⟨by decide,?_,?_,?_,?_⟩
    all_goals apply (test _ _ _ (by decide)).mpr; decide +kernel
  · apply bez 13 2 25 (-3) ⟨(⟨6,1⟩ : O),by decide⟩ ⟨(⟨7,-1⟩ : O),by decide⟩; decide
  · apply bez 41 2 (-295) 14 ⟨(⟨20,1⟩ : O),by decide⟩ ⟨(⟨21,-1⟩ : O),by decide⟩; decide
  · rw [← Ideal.span_singleton_one]; apply bez 500 1 (-95768) 383 (one_dvd _) (one_dvd _); decide

end
end MetaMathlibExt
