/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-!
# A cyclic ordinal comparison invisible to finite score audits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan describes event tests for finite laws. The common-audit
rational laws with a strict cycle of independent win margins are constructed here.
-/

@[expose] public section

namespace MathlibExt.Probability.AuditedOrdinalCycle
open Finset Matrix Module

private def sign {n : ℕ} (i j : Fin n) : ℚ := if i < j then -1 else if j < i then 1 else 0

private theorem opposite {n : ℕ} (i j : Fin n) : sign i j = -sign j i := by
  dsimp [sign]; split_ifs <;> first | omega | norm_num

private def cross {n : ℕ} (p q : Fin n → ℚ) := ∑ i,∑ j, sign i j * p i * q j

private theorem swap {n : ℕ} (p q : Fin n → ℚ) : cross p q = -cross q p := by
  dsimp [cross]; rw [sum_comm]; simp only [←sum_neg_distrib]; apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; rw [opposite j i]; ring

private theorem balance {n : ℕ} (p : Fin n → ℚ) : cross p p=0 := by linarith only [swap p p]

private theorem spread {n : ℕ} (d : Fin n → ℚ) (a b h : ℚ) :
    cross (fun i ↦ h+a*d i) (fun i ↦ h+b*d i) =
      h^2*cross (n:=n) 1 1 + a*h*cross d 1 + b*h*cross 1 d + a*b*cross d d := by
  dsimp only [cross,Pi.one_apply]; simp only [mul_one]
  have eq (i j : Fin n) : sign i j*(h+a*d i)*(h+b*d j) = h^2*sign i j +
      (a*h)*(sign i j*d i)+(b*h)*(sign i j*d j)+(a*b)*(sign i j*d i*d j) := by ring
  simp only [eq,sum_add_distrib,←mul_sum]

/-- **Win margin of two mass tables on an ordered set of scores.**
A score is a level in `Fin n` and a low or high mark; higher levels win, and within one level
the high mark beats the low mark. The first argument of each mass table is `false` for the low
mark and `true` for the high one. For mass tables `p` and `q`, `margin p q` is the sum of
`p s i * q t j` over the pairs of scores `(i, s)`, `(j, t)` in which the first beats the second,
minus the same sum over the pairs in which the second beats the first; equal scores count zero.
For probability laws drawn independently, this is the probability of a strict first win minus
that of a strict second win.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan compares finite laws through events. The two-draw ordinal
comparison is defined here. -/
def margin {n : ℕ} (p q : Bool → Fin n → ℚ) :=
  (∑ i,∑ j,(if i < j then (-1:ℚ) else if j < i then 1 else 0)*(p false i+p true i)*(q false j+q
      true j)) +
    ∑ i,(p true i*q false i-p false i*q true i)

/-- **Finitely many exact score audits can be blind to a strict three-way win cycle.**
Choose any $m$ rational score functions on the low and high marks at each of $n$ ordered
levels, where $n>2m+2$. Even if all $m$ expectations must equal those under the uniform
law, three strictly positive rational laws can beat one another in a cycle. Their three
strict-win margins are equal and positive, and their pointwise average is uniform. The
same laws pass every audit; no audit changes with the pair of contestants being compared.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan describes tests distinguishing finite laws. The cyclic
pairwise advantage at a fixed family of exact uniform audit readings is proved here. -/
theorem cycle (m n : ℕ) (room : 2 * m + 2 < n) (test : Fin m → Bool → Fin n → ℚ) :
    let b := (2*(n:ℚ))⁻¹
    ∃ (p q r : Bool → Fin n → ℚ) (e : ℚ), 0<e ∧
      (∀ f ∈ [p,q,r], (∀ t i,0<f t i) ∧ (∑ i,(f false i+f true i))=1 ∧
        ∀ a,(∑ i,(f false i*test a false i+f true i*test a true i))=
          ∑ i,(b*test a false i+b*test a true i)) ∧
      (∀ t i,p t i+q t i+r t i=3*b) ∧ margin p q=e ∧ margin q r=e ∧ margin r p=e := by
  classical
  intro b
  let T := Option (Option (Fin m × Bool))
  let M : Matrix T (Fin n) ℚ := fun a i ↦ match a with
    | none => 1
    | some none => ∑ j,sign i j
    | some (some (k,t)) => test k t i
  have ni : ¬Function.Injective M.mulVecLin := by
    intro h; have z := LinearMap.finrank_le_finrank_of_injective h
    simp [T,Fintype.card_prod,Fintype.card_option] at z; omega
  obtain ⟨f,g,eq,ne⟩ := Function.not_injective_iff.mp ni
  let d := f-g; have dn : d≠0 := sub_ne_zero.mpr ne
  have ker : M.mulVecLin d=0 := by rw [show d=f-g by rfl,map_sub,eq,sub_self]
  have audit (a : T) : (∑ i,M a i*d i)=0 := congrFun ker a
  have total : ∑ i,d i=0 := by simpa [M] using audit none
  have orth : cross d 1=0 := by
    have t := audit (some none); dsimp only [M] at t; dsimp [cross]
    simpa only [sum_mul,mul_one] using t
  have tst (a t) : (∑ i,test a t i*d i)=0 := audit (some (some (a,t)))
  have norm : 0<(∑ i,d i^2) := by
    have ex : ∃ i,d i≠0 := by by_contra! h; exact dn (funext h)
    obtain ⟨i,h⟩ := ex; exact sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero h⟩
  have np : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have bp : 0<b := by dsimp [b]; positivity
  obtain ⟨s,sp,small⟩ := exists_pos_mul_lt bp (∑ i,|d i|)
  let P := fun (a c : ℚ) (t : Bool) (i : Fin n) ↦ b+s*(if t then c else a)*d i
  have fine (i : Fin n) : |s*d i|<b := by
    rw [abs_mul,abs_of_pos sp,mul_comm]
    exact (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ ↦ abs_nonneg (d j)) (mem_univ i))
        sp.le).trans_lt small
  have passed (a c : ℚ) (la : |a|≤1) (lc : |c|≤1) :
      (∀ t i,0<P a c t i) ∧ (∑ i,(P a c false i+P a c true i))=1 ∧
        ∀ k,(∑ i,(P a c false i*test k false i+P a c true i*test k true i))=
          ∑ i,(b*test k false i+b*test k true i) := by
    refine ⟨?_,?_,?_⟩
    · intro t i; have h : |(if t then c else a)*(s*d i)|<b := by
        rw [abs_mul]; apply lt_of_le_of_lt _ (fine i)
        have bound : |(if t then c else a)| ≤ 1 := by cases t <;> assumption
        simpa using mul_le_mul_of_nonneg_right bound (abs_nonneg (s*d i))
      dsimp only [P]; nlinarith only [(abs_lt.mp h).1]
    · dsimp [P]
      simp only [sum_add_distrib, ←mul_sum, total, mul_zero, add_zero, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp [b]; field_simp; ring
    · intro k; dsimp only [P,Bool.false_eq_true,ite_false,ite_true]
      simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
      simp_rw [mul_comm (d _) (test k _ _),tst]; ring
  have battle (a c u v : ℚ) : margin (P a c) (P u v)=(c*u-a*v)*s^2*(∑ i,d i^2) := by
    have marg (a c : ℚ) i : P a c false i+P a c true i = 2*b+(s*(a+c))*d i := by simp [P]; ring
    change cross (fun i ↦ P a c false i+P a c true i)
      (fun i ↦ P u v false i+P u v true i) + _ = _
    simp_rw [marg]; rw [spread,balance,balance,orth,swap (1 : Fin n → ℚ) d,orth]
    simp only [neg_zero,mul_zero,add_zero,zero_add]
    have e i : P a c true i*P u v false i-P a c false i*P u v true i =
        (b*s*(c+u-a-v))*d i+((c*u-a*v)*s^2)*d i^2 := by simp [P]; ring
    simp only [e,sum_add_distrib,←mul_sum,total,mul_zero,zero_add]
  let e := s^2*(∑ i,d i^2)
  refine ⟨P 0 1,P 1 0,P (-1) (-1),e,mul_pos (sq_pos_of_pos sp) norm,?_,?_,?_,?_,?_⟩
  · intro h mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> apply passed <;> norm_num
  · intro t i; cases t <;> simp [P] <;> ring
  all_goals rw [battle]; dsimp [e]; ring

end MathlibExt.Probability.AuditedOrdinalCycle
