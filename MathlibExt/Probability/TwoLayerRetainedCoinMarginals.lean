/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Conditional bit marginals across two Hamming layers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite draws, pp. 24–25; §2.2.3, repetition, pp. 22–23. Vadhan uses
independent repetitions. The two-layer censoring inverse and endpoint obstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.TwoLayerRetainedCoinMarginals
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Conditional odds-product mass of a selected pattern.** Within a nonempty
family of retained subsets, independent positive coin odds give each set mass proportional
to the product of its members' odds. The formula below is used only on retained patterns.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite draws, pp. 24–25; §2.2.3, repetition, pp. 22–23. Vadhan samples
independent trials. The retained pattern weight is defined here. -/
noncomputable def mass (A : Finset (Finset I)) (u : I → ℝ) (S : Finset I) :=
  (∏ i ∈ S,u i)/(∑ T ∈ A,∏ i ∈ T,u i)

/-- **Pooled conditional bit marginals identify all coin odds on two distinct layers.**
Assume independent strictly interior coins. Retain two feasible distinct success counts,
with at least one count strictly between zero and the panel size. The retained data consist
only of the marginal chance each label is present, pooled across both counts. They
uniquely determine all positive odds, without any retention frequency. Retaining only the
empty and full patterns instead leaves precisely the product of odds observable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite draws, pp. 24–25; §2.2.3, repetition, pp. 22–23. Vadhan analyzes
independent trials. The two-layer pooled marginal inverse and the endpoint-layer ambiguity are
proved here. -/
theorem identify (k l : ℕ) (posK : 0 < k) (intK : k < Fintype.card I) (cap : l ≤ Fintype.card I)
    (diff : k ≠ l) (u v : I → ℝ) (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i) :
    let A := univ.filter (fun S : Finset I ↦ S.card=k ∨ S.card=l)
    let marg := fun (w : I → ℝ) i ↦ ∑ S ∈ A,if i∈S then mass A w S else 0
    (marg u=marg v ↔ u=v) ∧
      ((mass ({∅,univ} : Finset (Finset I)) u univ=mass {∅,univ} v univ) ↔
        (∏ i,u i)=∏ i,v i) := by
  classical
  intro A marg
  have makeSet (m : ℕ) (bound : m ≤ Fintype.card I) : ∃ S : Finset I,S.card=m := by
    obtain ⟨s,_,h⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using bound)
    exact ⟨s,h⟩
  obtain ⟨K,hK⟩ := makeSet k intK.le; obtain ⟨L,hL⟩ := makeSet l cap
  have mem {S : Finset I} : S∈A ↔ S.card=k ∨ S.card=l := by simp [A]
  let Z := fun w : I → ℝ ↦ ∑ S ∈ A,∏ i ∈ S,w i
  have Zpos w (p : ∀ i,0 < w i) : 0 < Z w :=
    sum_pos (fun S _ ↦ prod_pos (fun i _ ↦ p i)) ⟨K,mem.mpr (Or.inl hK)⟩
  have mu w (p : ∀ i,0 < w i) S : 0 < mass A w S := div_pos (prod_pos (fun i _ ↦ p i)) (Zpos w p)
  have norm w (p : ∀ i,0 < w i) : (∑ S ∈ A,mass A w S)=1 := by
    dsimp [mass]; rw [← sum_div]; exact div_self (Zpos w p).ne'
  let z := fun i ↦ Real.log (u i)-Real.log (v i); let c := Real.log (Z u)-Real.log (Z v)
  let d := fun S ↦ mass A u S-mass A v S
  have logs S : Real.log (mass A u S)-Real.log (mass A v S)=(∑ i ∈ S,z i)-c := by
    dsimp [mass,z,c,Z]; rw [Real.log_div (prod_pos (fun i _ ↦ pu i)).ne' (Zpos u pu).ne',
      Real.log_div (prod_pos (fun i _ ↦ pv i)).ne' (Zpos v pv).ne',
      Real.log_prod (fun i _ ↦ (pu i).ne'),Real.log_prod (fun i _ ↦ (pv i).ne'),
      sum_sub_distrib]; ring
  constructor
  · constructor; swap; · rintro rfl; rfl
    intro same
    have moment (w : I → ℝ) : (∑ S ∈ A,mass A w S*(∑ i ∈ S,z i))=∑ i,marg w i*z i := by
      dsimp only [marg]; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro S _
      rw [mul_sum]; simp only [ite_mul,zero_mul,← sum_filter]; simp
    have zero : (∑ S ∈ A,d S*((∑ i ∈ S,z i)-c))=0 := by
      dsimp only [d]; simp_rw [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,moment,
        norm u pu,norm v pv,same]; ring
    have nonneg S : 0 ≤ d S*((∑ i ∈ S,z i)-c) := by
      rw [← logs]; dsimp only [d]; rcases le_total (mass A u S) (mass A v S) with le|le
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le)
          (sub_nonpos.mpr (Real.log_le_log (mu u pu S) le))
      · exact mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (Real.log_le_log (mu v pv S) le))
    have constant S (hs : S∈A) : (∑ i ∈ S,z i)=c := by
      have h := (sum_eq_zero_iff_of_nonneg (fun S _ ↦ nonneg S)).mp zero S hs
      rcases mul_eq_zero.mp h with eq|eq
      · have e := sub_eq_zero.mp eq; have hh := logs S
        rw [show mass A u S=mass A v S from e] at hh; linarith
      · exact sub_eq_zero.mp eq
    have equal (i j : I) : z i=z j := by
      by_cases eq : i=j; · rw [eq]
      have room : k-1 ≤ ((univ.erase i).erase j).card := by
        rw [card_erase_of_mem (by simp [Ne.symm eq]),card_erase_of_mem (mem_univ i),card_univ]
        omega
      obtain ⟨T,sub,size⟩ := exists_subset_card_eq room
      have ni : i∉T := fun h ↦ by have := sub h; simp at this
      have nj : j∉T := fun h ↦ by have := sub h; simp at this
      have rd (i : I) (ne : i∉T) : insert i T∈A :=
        mem.mpr (Or.inl (by rw [card_insert_of_notMem ne,size]; omega))
      have x := constant (insert i T) (rd i ni); have y := constant (insert j T) (rd j nj)
      rw [sum_insert ni] at x; rw [sum_insert nj] at y; linarith only [x,y]
    funext i; have cz (T : Finset I) (ht : T∈A) : (T.card:ℝ)*z i=c := by
      have h := constant T ht
      have sc := sum_congr (s₁ := T) rfl (fun t _ ↦ equal t i)
      rw [sc,sum_const,nsmul_eq_mul] at h; exact h
    have x := cz K (mem.mpr (Or.inl hK)); have y := cz L (mem.mpr (Or.inr hL))
    rw [hK] at x; rw [hL] at y; have prod : ((k:ℝ)-l)*z i=0 := by linear_combination x-y
    have nz : (k:ℝ)≠l := by exact_mod_cast diff
    have eq := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr nz)
    exact Real.log_injOn_pos (pu i) (pv i) (sub_eq_zero.mp eq)
  · have non : (univ : Finset I)≠∅ := by intro e; have h := congrArg card e; simp at h; omega
    have empty : (∅ : Finset I) ∉ ({univ} : Finset (Finset I)) := by simp [Ne.symm non]
    dsimp only [mass]; rw [sum_insert empty,sum_insert empty]; simp only [prod_empty,sum_singleton]
    have U := prod_pos (s := (univ : Finset I)) (fun i _ ↦ pu i)
    have V := prod_pos (s := (univ : Finset I)) (fun i _ ↦ pv i)
    constructor
    · intro h; field_simp at h; nlinarith only [h]
    · intro h; rw [h]

end MathlibExt.Probability.TwoLayerRetainedCoinMarginals
