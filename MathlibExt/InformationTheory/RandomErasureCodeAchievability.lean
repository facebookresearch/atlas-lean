/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin

namespace InformationTheory

open Finset

private lemma halves {M : ℕ} {i j : Fin M} (ne : i ≠ j) :
    (∑ v : Fin M → Bool, if v i=v j then (1:ℝ) else 0) = Fintype.card (Fin M → Bool)/2 := by
  classical
  let E := Equiv.funSplitAt i Bool
  let S := {j : Fin M // j≠i} → Bool
  have a (b : Bool) (s : S) : E.symm (b,s) i=b := congrArg Prod.fst (E.apply_symm_apply (b,s))
  have z (b : Bool) (s : S) : E.symm (b,s) j=s ⟨j,ne.symm⟩ :=
    congrArg (fun t : Bool × S => t.2 ⟨j,ne.symm⟩) (E.apply_symm_apply (b,s))
  have card := Fintype.card_congr E
  change Fintype.card (Fin M → Bool)=Fintype.card (Bool × S) at card
  rw [← Equiv.sum_comp E.symm,Fintype.sum_prod_type,card,Fintype.card_prod,Fintype.card_bool]
  simp only [a,z];rw [sum_comm];simp [S]

/-- **A binary erasure code attains a binomially averaged collision bound without feedback.**
For $M>0$ equiprobable messages and $n$ binary channel uses, let each coordinate be erased
independently with probability $d\in[0,1]$. There is a deterministic codebook and a decoder
using only the visible positions and their values for which mean error is at most
$\mathbb E[\min\{1,(M-1)2^{-S}/2\}]$, where $S$ is the number of visible bits and has law
$\mathrm{Bin}(n,1-d)$. Codewords need not be distinct.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Theorem 18.6 (DT bound), (18.11), p. 356 (not read; unverified), specialized
to $n$ uses of the erasure channel with uniform input; Exercise IV.4(c), (IV.2), p. 460, is its
corollary for $M=2^k$. The evaluation of the information density as $S\log 2$ for the erasure
channel is derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem random_erasure_code_achievability (n M : ℕ) (hM : 0 < M) (d : ℝ)
    (hd : d ∈ Set.Icc 0 1) :
    let weight := fun j : ℕ => (1-d)^j*d^(n-j)
    let ub := fun j : ℕ => min 1 (((M:ℝ)-1)/(2*(2:ℝ)^j))
    ∃ (K : Fin n → Fin M → Bool) (D : (s : Finset (Fin n)) → (s → Bool) → Fin M),
      (∑ s : Finset (Fin n), weight s.card * ((∑ i : Fin M,
        if D s (fun t => K t i) = i then (0:ℝ) else 1)/M)) ≤
      ∑ j ∈ range (n+1),(n.choose j:ℝ)*weight j*ub j := by
  classical
  -- The decoder chooses the first message consistent with the received bits, and distinct
  -- earlier rivals are charged individually.
  intro weight ub
  let U := Fin n → Fin M → Bool
  let C : ℝ := Fintype.card U
  have posM : (0:ℝ)<M := Nat.cast_pos.mpr hM
  have posC : 0<C := Nat.cast_pos.mpr Fintype.card_pos
  let obs := fun (K : U) (s : Finset (Fin n)) (i : Fin M) (v : s) => K v i
  let dec := fun (K : U) (s : Finset (Fin n)) (y : s → Bool) =>
    let G := univ.filter (fun i => obs K s i=y)
    if h : G.Nonempty then G.min' h else ⟨0,hM⟩
  let err := fun K s i => if dec K s (obs K s i)=i then (0:ℝ) else 1
  let same := fun (K : U) (s : Finset (Fin n)) (i j : Fin M) =>
    if obs K s i=obs K s j then (1:ℝ) else 0
  have collision s i j (ne : i≠j) : (∑ K,same K s i j)=C/(2:ℝ)^s.card := by
    let f := fun (t : Fin n) (v : Fin M → Bool) => if t∈s then (if v i=v j then (1:ℝ) else 0) else 1
    have eq K : same K s i j=∏ t,f t (K t) := by
      dsimp only [f];rw [← prod_filter,Finset.prod_boole];dsimp only [same]
      congr 1;apply propext;constructor
      · intro h t ht;exact congrFun h ⟨t,(mem_filter.mp ht).2⟩
      · intro h;funext t;exact h t (mem_filter.mpr ⟨mem_univ _,t.2⟩)
    have sum t : (∑ v, f t v)=if t∈s then (Fintype.card (Fin M → Bool):ℝ)/2 else
        Fintype.card (Fin M → Bool) := by
      by_cases h : t∈s <;> simp [f,h,halves ne]
    simp_rw [eq];rw [← Fintype.prod_sum];simp_rw [sum]
    let B : ℝ := Fintype.card (Fin M → Bool)
    have factor t : (if t∈s then B/2 else B)=B*(if t∈s then 1/2 else 1) := by split <;> ring
    change (∏ t,if t∈s then B/2 else B)=_;simp_rw [factor];rw [prod_mul_distrib,← prod_filter]
    simp [C,U,B,div_eq_mul_inv]
  have pair K s i : err K s i ≤ ∑ j ∈ Iio i,same K s j i := by
    let G := univ.filter (fun j => obs K s j=obs K s i)
    have mem : i ∈ G := by simp [G]
    have non : G.Nonempty := ⟨i,mem⟩
    have nn j : 0≤same K s j i := by dsimp only [same];split <;> norm_num
    dsimp only [err,dec];change (if (if h : G.Nonempty then G.min' h else _) = i then _ else _)≤_
    rw [dite_eq_left non];split_ifs with h
    · exact sum_nonneg (fun j _ => nn j)
    · have lt := lt_of_le_of_ne (min'_le G i mem) h
      have eq := (mem_filter.mp (min'_mem G non)).2
      simpa [same,eq] using single_le_sum (s := Iio i) (fun j _ => nn j) (mem_Iio.mpr lt)
  let avg := fun K s => (∑ i,err K s i)/M
  have mean (s : Finset (Fin n)) : (∑ K : U,avg K s) ≤ C*ub s.card := by
    change _ ≤ C*min _ _;rw [mul_min_of_nonneg _ _ posC.le];apply le_min
    · have pt K : avg K s≤1 := by
        apply (div_le_one posM).mpr
        calc
          (∑ i,err K s i) ≤ ∑ _ : Fin M,(1:ℝ) := sum_le_sum fun i _ => by
            dsimp [err];split <;> norm_num
          _ = _ := by simp
      simpa [C] using sum_le_sum (s := univ) (fun K _ => pt K)
    · dsimp only [avg];rw [← sum_div,sum_comm];apply (div_le_iff₀ posM).mpr
      have per i : (∑ K : U,err K s i)≤(i.val:ℝ)*(C/(2:ℝ)^s.card) := by
        have h := sum_le_sum (s := univ) fun K _ => pair K s i
        rw [sum_comm] at h
        calc _ ≤ _ := h
             _ = ∑ _ ∈ Iio i,C/(2:ℝ)^s.card :=
               sum_congr rfl (fun j hj => collision s _ _ (mem_Iio.mp hj).ne)
             _ = _ := by simp [Fin.card_Iio,nsmul_eq_mul]
      have h := sum_le_sum (s := univ) fun i _ => per i;rw [← sum_mul] at h
      have idx : (∑ i : Fin M,(i.val:ℝ))*2=M*((M:ℝ)-1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ))]
        have h := congrArg (fun k:ℕ => (k:ℝ)) (sum_range_id_mul_two M)
        simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_sub hM,Nat.cast_one] using h
      apply h.trans;field_simp;nlinarith [congrArg (fun x => x*C) idx]
  have regroup := sum_powerset (univ : Finset (Fin n)) fun s => weight s.card*ub s.card
  simp only [powerset_univ,card_univ,Fintype.card_fin] at regroup
  let bound := ∑ j ∈ range (n+1),(n.choose j:ℝ)*weight j*ub j
  have eq : (∑ s : Finset (Fin n),weight s.card*ub s.card)=bound := by
    rw [regroup];apply sum_congr rfl;intro j _;rw [sum_powersetCard j univ (fun j => weight j*ub j)]
    simp [nsmul_eq_mul,mul_assoc]
  have non j : 0≤weight j := mul_nonneg (pow_nonneg (sub_nonneg.mpr hd.2) _) (pow_nonneg hd.1 _)
  have total : (∑ K : U,∑ s : Finset (Fin n),weight s.card*avg K s) ≤ ∑ _ : U,bound := by
    rw [sum_comm]; simp_rw [← mul_sum];simp only [sum_const,card_univ,nsmul_eq_mul]
    change _ ≤ C*bound;rw [← eq,mul_sum];apply sum_le_sum;intro s _
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (mean s) (non s.card)
  obtain ⟨K,_,h⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨K,dec K,h⟩

end InformationTheory
