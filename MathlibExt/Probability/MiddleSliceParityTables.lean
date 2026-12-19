/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic

/-!
# Single middle-slice probes for a homogeneous parity table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. The one-slice recovery of
all pure-order parity coefficients is proved here.
-/

@[expose] public section

namespace MathlibExt.Probability.MiddleSliceParityTables
open Polynomial Finset

-- Generating polynomial for a probe with d+1 marked and d unmarked coordinates.
private theorem paired (d : ℕ) :
    (1-X : ℚ[X])^(d+1)*(1+X)^d=(1-X)*(1-X^2)^d := by
  rw [pow_succ']; rw [mul_assoc,←mul_pow]; congr 2; ring

private theorem expandTwo (d : ℕ) :
    (expand ℚ 2) ((1-X : ℚ[X])^d)=(1-X^2)^d := by simp

private theorem evenNonzero (d j : ℕ) (hj : j ≤ d) :
    ((1-X^2 : ℚ[X])^d).coeff (2*j) ≠ 0 := by
  rw [←expandTwo,coeff_expand_mul' (by decide : 0 < 2)]
  have e : (1-X : ℚ[X])=C (-1)*(X+C (-1)) := by simp; ring
  rw [e,mul_pow,←map_pow,coeff_C_mul,coeff_X_add_C_pow]
  exact mul_ne_zero (neg_one_pow_ne_zero _) (mul_ne_zero (neg_one_pow_ne_zero _)
    (by exact_mod_cast (Nat.choose_pos hj).ne'))

private theorem oddCoeff (d j : ℕ) : ((1-X^2 : ℚ[X])^d).coeff (2*j+1)=0 := by
  rw [←expandTwo,coeff_expand (by decide : 0 < 2),ite_eq_right (by omega : ¬2∣2*j+1)]

private theorem center_ne (d : ℕ) :
    ((1-X : ℚ[X])^(d+1)*(1+X)^d).coeff (d+1)≠0 := by
  rw [paired,sub_mul,one_mul,coeff_sub,coeff_X_mul]
  rcases Nat.even_or_odd d with ⟨k,e⟩|⟨k,e⟩
  · have eq : d=2*k := by omega
    rw [eq,oddCoeff,zero_sub]; exact neg_ne_zero.mpr (evenNonzero _ _ (by omega))
  · have eq : d=2*k+1 := by omega
    rw [eq,show 2*k+1+1=2*(k+1) by omega,oddCoeff,sub_zero]
    exact evenNonzero _ _ (by omega)

private def mark (x : Finset ℕ) (i : ℕ) : ℚ := if i ∈ x then -1 else 1
private def chi (x s : Finset ℕ) := ∏ i ∈ s, mark x i
private def readout (u : Finset ℕ) (w : Finset ℕ → ℚ) (x : Finset ℕ) :=
  ∑ s ∈ u.powerset, w s * chi x s

private theorem freshProbe {a : ℕ} {u : Finset ℕ} (ha : a ∉ u) (w) (x : Finset ℕ) :
    readout u w (insert a x) = readout u w x := by
  apply sum_congr rfl; intro s hs; congr 1; apply prod_congr rfl; intro i hi
  have ne : i ≠ a := fun e ↦ ha (e ▸ mem_powerset.mp hs hi)
  simp [mark,ne]

private theorem cut {a : ℕ} {u : Finset ℕ} (ha : a ∉ u) (w) (x : Finset ℕ) :
    readout (insert a u) w x = readout u w x +
      mark x a * readout u (fun s ↦ w (insert a s)) x := by
  unfold readout; rw [sum_powerset_insert ha,mul_sum]; congr 1; apply sum_congr rfl
  intro s hs; have ne : a∉s := fun h ↦ ha (mem_powerset.mp hs h)
  simp only [chi,prod_insert ne]; ring

private theorem diff {a b : ℕ} {u x : Finset ℕ} (ha : a ∉ u) (hb : b ∉ u) (ab : a ≠ b)
    (sub : x ⊆ u) (w : Finset ℕ → ℚ) :
    readout (insert a (insert b u)) w (insert b x) -
      readout (insert a (insert b u)) w (insert a x) =
      2*readout u (fun s ↦ w (insert a s)-w (insert b s)) x := by
  have aU : a∉insert b u := by simp [ab,ha]
  have ax : a∉x := fun h ↦ ha (sub h); have bx : b∉x := fun h ↦ hb (sub h)
  simp only [cut aU,cut hb,freshProbe ha,freshProbe hb]
  simp only [mark,mem_insert,eq_self,ite_true,ab,ab.symm,ax,bx,or_false,ite_false]
  simp only [readout,sub_mul,sum_sub_distrib]; ring

private theorem diagonal (u x : Finset ℕ) (d : ℕ) (xu : x ⊆ u) (xs : x.card = d + 1)
    (ns : u.card = 2 * d + 1) : (∑ s ∈ u.powerset, if s.card = d + 1 then chi x s else 0) ≠ 0 := by
  let K : ℚ[X] := ∏ i∈u, (1+C (mark x i)*X)
  have coeff : K.coeff (d+1)=∑ s∈u.powerset, if s.card=d+1 then chi x s else 0 := by
    dsimp only [K]; rw [prod_one_add,finsetSum_coeff]; apply sum_congr rfl; intro s _
    rw [prod_mul_distrib,←map_prod,prod_const,C_mul_X_pow_eq_monomial,coeff_monomial]
    split_ifs <;> simp_all [chi]
  have pol : K=(1-X)^(d+1)*(1+X)^d := by
    unfold K
    rw [←prod_sdiff xu]
    have e (i) (hi : i∈x) : (1+C (mark x i)*X:ℚ[X])=1-X := by
      simp [mark,hi]
      ring
    have f (i) (hi : i∈u\x) : (1+C (mark x i)*X:ℚ[X])=1+X := by simp [mark,(mem_sdiff.mp hi).2]
    rw [prod_congr rfl f,prod_congr rfl e,prod_const,prod_const,xs,card_sdiff_of_subset xu,ns]
    rw [xs,show 2*d+1-(d+1)=d by omega,mul_comm]
  rw [←coeff,pol]; exact center_ne d

private theorem connected {u : Finset ℕ} (k : ℕ) (w : Finset ℕ → ℚ)
    (move : ∀ s ⊆ u, s.card = k → ∀ a ∈ s, ∀ b ∈ u, b ∉ s → w (insert b (s.erase a)) = w s)
    {s t : Finset ℕ} (su : s ⊆ u) (tu : t ⊆ u) (hs : s.card = k) (ht : t.card = k) :
    w s = w t := by
  classical
  generalize h : (s\t).card = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases st : s⊆t
    · rw [eq_of_subset_of_card_le st (by omega)]
    have ts : ¬t⊆s := fun h ↦ st ((eq_of_subset_of_card_le h (by omega)).symm ▸ Subset.rfl)
    obtain ⟨a,ha⟩ := sdiff_nonempty.mpr st; obtain ⟨b,hb⟩ := sdiff_nonempty.mpr ts
    obtain ⟨as',at'⟩ := mem_sdiff.mp ha; obtain ⟨bt,bs⟩ := mem_sdiff.mp hb
    let v := insert b (s.erase a)
    have diffEq : v\t=(s\t).erase a := by ext i; simp [v]; grind
    have lower : (v\t).card < n := by
      rw [diffEq,card_erase_of_mem ha,←h]
      have pos := card_pos.mpr ⟨a,ha⟩
      omega
    have vs : v⊆u := insert_subset (tu bt) ((erase_subset ..).trans su)
    have bk : b∉s.erase a := fun hx ↦ bs ((erase_subset ..) hx)
    have vk : v.card=k := by
      rw [show v=insert b (s.erase a) from rfl,card_insert_of_notMem bk,card_erase_of_mem as']
      have p := card_pos.mpr ⟨a,as'⟩
      omega
    exact (move s su hs a as' b (tu bt) bs).symm.trans (ih _ lower vs vk rfl)

private theorem finish {u : Finset ℕ} (d : ℕ) (nu : u.card = 2 * d + 1) (w : Finset ℕ → ℚ)
    (off : ∀ s ⊆ u, s.card ≠ d + 1 → w s = 0)
    (obs : ∀ x ⊆ u, x.card = d + 1 → readout u w x = 0)
    (moves : ∀ s ⊆ u, s.card = d + 1 → ∀ a ∈ s, ∀ b ∈ u, b ∉ s → w (insert b (s.erase a)) = w s) :
    ∀ s⊆u,s.card=d+1 → w s=0 := by
  intro x xu xc
  have e (s) (hs : s∈u.powerset) : w s*chi x s =
      w x*(if s.card=d+1 then chi x s else 0) := by
    by_cases h : s.card=d+1
    · rw [connected (d+1) w moves (mem_powerset.mp hs) xu h xc,ite_eq_left h]
    · rw [off _ (mem_powerset.mp hs) h,ite_eq_right h,mul_zero,zero_mul]
  have z := obs x xu xc; unfold readout at z
  rw [sum_congr rfl e,←mul_sum] at z
  exact (mul_eq_zero.mp z).resolve_right (diagonal u x d xu xc nu)

private theorem inject (d : ℕ) (u : Finset ℕ) (nu : u.card = 2 * d + 1) (w : Finset ℕ → ℚ)
    (off : ∀ s ⊆ u, s.card ≠ d + 1 → w s = 0) (obs : ∀ x ⊆ u, x.card = d + 1 → readout u w x = 0) :
    ∀ s⊆u,s.card=d+1 → w s=0 := by
  induction d generalizing u w with
  | zero =>
    apply finish 0 nu w off obs; intro s su sc a ha b hb bs
    have eq : s=u := eq_of_subset_of_card_le su (by omega)
    exact (bs (eq ▸ hb)).elim
  | succ d ih =>
    apply finish (d+1) nu w off obs
    intro s su sc a ha b hb bs
    have ab : a≠b := fun e ↦ bs (e ▸ ha)
    let v := (u.erase a).erase b
    have bv : b∈u.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
    have au : a∈u := su ha
    have sz : v.card=2*d+1 := by
      dsimp only [v]; rw [card_erase_of_mem bv,card_erase_of_mem au]; omega
    have back : insert a (insert b v)=u := by dsimp only [v]; rw [insert_erase bv,insert_erase au]
    have vu : v⊆u := (erase_subset ..).trans (erase_subset ..)
    have av : a∉v := fun h ↦ (notMem_erase a u) ((erase_subset ..) h)
    have nv : b ∉ v := notMem_erase b (u.erase a)
    let D := fun t ↦ w (insert a t)-w (insert b t)
    have gate (t) (tv : t⊆v) (tc : t.card≠d+1) : D t=0 := by
      have A : a∉t := fun h ↦ av (tv h); have B : b∉t := fun h ↦ nv (tv h)
      dsimp only [D]
      rw [off _ (insert_subset au (tv.trans vu)) (by rw [card_insert_of_notMem A]; omega),
        off _ (insert_subset hb (tv.trans vu)) (by rw [card_insert_of_notMem B]; omega),sub_zero]
    have see (x) (xv : x⊆v) (xc : x.card=d+1) : readout v D x=0 := by
      have e := diff av nv ab xv w; rw [back] at e
      have A : a∉x := fun h ↦ av (xv h); have B : b∉x := fun h ↦ nv (xv h)
      rw [obs _ (insert_subset hb (xv.trans vu)) (by rw [card_insert_of_notMem B,xc]),
        obs _ (insert_subset au (xv.trans vu)) (by rw [card_insert_of_notMem A,xc])] at e
      change 0-0=2*readout v D x at e; linarith
    have sub : s.erase a⊆v := by
      apply subset_erase.mpr; refine ⟨erase_subset_erase a su,fun h ↦ bs ((erase_subset ..) h)⟩
    have eq := ih v sz D gate see (s.erase a) sub (by rw [card_erase_of_mem ha]; omega)
    dsimp only [D] at eq; rw [insert_erase ha] at eq; exact (sub_eq_zero.mp eq).symm

/-- **One middle Hamming slice identifies every fixed-order parity interaction in odd dimension.**
On $2d+1$ named bits, assign an arbitrary rational weight to each $(d+1)$-coordinate
interaction. Probe a bit word by adding these weights with sign negative precisely for
an odd overlap with its marked positions. Only probes with exactly $d+1$ marked bits are
available. Equal readings on that single slice force equality of every weight at the
specified order. Nothing is inferred about coefficients at other orders. No symmetry of
the coefficient table is required. Subtracting two probes which exchange one marked and
one unmarked bit reduces the question to the smaller odd-dimensional slice; a nonzero
signed slice sum distinguishes the common coefficient left by these swaps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines Hamming distance by the fraction of coordinates
where words differ. The recovery of all pure-order parity coefficients on one fixed-weight slice
is proved here. -/
theorem recover (d : ℕ) (u : Finset ℕ) (size : u.card = 2 * d + 1) (f g : Finset ℕ → ℚ)
    (agree : ∀ x ⊆ u, x.card = d + 1 →
      (∑ s ∈ u.powersetCard (d + 1), f s * ∏ i ∈ s, (if i ∈ x then (-1 : ℚ) else 1)) =
       ∑ s ∈ u.powersetCard (d + 1), g s * ∏ i ∈ s, (if i ∈ x then (-1 : ℚ) else 1)) :
    ∀ s⊆u,s.card=d+1 → f s=g s := by
  let w := fun s : Finset ℕ ↦ if s.card=d+1 then f s-g s else 0
  have off (s : Finset ℕ) (_ : s⊆u) (h : s.card≠d+1) : w s=0 := by simp [w,h]
  have obs (x : Finset ℕ) (h : x⊆u) (k : x.card=d+1) : readout u w x=0 := by
    have e := sub_eq_zero.mpr (agree x h k); dsimp only [readout,w,chi,mark]
    simp only [ite_mul,zero_mul,←sum_filter,←powersetCard_eq_filter,sub_mul,sum_sub_distrib]
    exact e
  intro s su sk; have e := inject d u size w off obs s su sk
  exact sub_eq_zero.mp (by simpa [w,sk] using e)

end MathlibExt.Probability.MiddleSliceParityTables
