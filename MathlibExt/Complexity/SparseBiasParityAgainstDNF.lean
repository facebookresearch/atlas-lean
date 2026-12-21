/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real

/-- **Small negative width forces parity errors in the singleton and doubleton layers of the
sparse cube.**
For each term of a DNF let its positive and negative literals be sets of bit indices. If
no term uses more than $w$ negative literals and $n\ge4(w+1)$, under independent bits of
bias $1/n$ its disagreement probability with odd parity is at least $1/8$. In particular
this holds for every DNF of total width at most $w$. A subset denotes the true indices;
contradictory terms and the empty family are permitted.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.38(b), p. 322, which asks for constant separation from
bounded-width DNF at bias 1/n. The explicit singleton-to-doubleton counting lower bound, and the
resulting eventual error floor for fixed width, are proved here; no junta theorem is claimed. -/
theorem sparse_bias_parity_against_dnf {n w : ℕ} (hn : 4 * (w + 1) ≤ n)
    (D : Finset (Finset (Fin n) × Finset (Fin n))) (width : ∀ t ∈ D, t.2.card ≤ w) :
    let F := fun x : Finset (Fin n) => ∃ t ∈ D, t.1 ⊆ x ∧ Disjoint t.2 x
    let p := 1/(n:ℝ)
    let B := (univ : Finset (Finset (Fin n))).filter fun x => ¬(F x ↔ Odd x.card)
    (1:ℝ)/8 ≤ ∑ x ∈ B,p^x.card*(1-p)^(n-x.card) := by
  classical
  intro F p B
  let A := univ.filter fun i : Fin n => F {i}
  let E := univ.filter fun x : Finset (Fin n) => x.card=2 ∧ F x
  have count (i : Fin n) (hi : i∈A) : n-1-w≤(E.filter (fun x => i∈x)).card := by
    obtain ⟨t,ht,hpos,hneg⟩ := (mem_filter.mp hi).2
    let J := (insert i t.2)ᶜ
    have js : n-1-w≤J.card := by
      dsimp only [J]; rw [card_compl,Fintype.card_fin]; have := card_insert_le i t.2
      have := width t ht; omega
    apply js.trans; apply card_le_card_of_injOn (fun j => {i,j})
    · intro j hj; have nj : j≠i ∧ j∉t.2 := by simpa [J,and_comm] using hj
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,by simp [nj.1.symm],t,ht,?_,?_⟩,by simp⟩
      · exact hpos.trans (by simp)
      · apply disjoint_left.mpr; intro k hk hx; rcases mem_insert.mp hx with rfl|h
        · exact disjoint_left.mp hneg hk (by simp)
        · exact nj.2 (mem_singleton.mp h ▸ hk)
    · intro j hj k hk eq; have ne : j≠i := fun e => (mem_compl.mp hj) (e ▸ mem_insert_self ..)
      have h : j∈({i,k}:Finset (Fin n)) := by
        change ({i,j}:Finset (Fin n))={i,k} at eq; rw [← eq]; simp
      simpa [ne] using h
  have incidence : A.card*(n-1-w) ≤ 2*E.card := by
    have h := sum_le_sum (s := A) count
    simp only [sum_const,nsmul_eq_mul] at h; apply h.trans
    simp_rw [card_filter]; rw [sum_comm]; apply le_trans (sum_le_sum (fun x hx => ?_))
      (show (∑ _x∈E, 2)=2*E.card by simp [mul_comm]).le
    have sub : A.filter (fun i => i∈x) ⊆ x := fun i hi => (mem_filter.mp hi).2
    rw [← card_filter]; exact (card_le_card sub).trans_eq (mem_filter.mp hx).2.1
  let M := Aᶜ.image (fun i : Fin n => ({i}:Finset (Fin n)))
  have ms : M⊆B := by
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have notf : ¬F {i} := by simpa [A] using hi
    simp [B,notf]
  have es : E⊆B := by
    intro x hx; obtain ⟨k,h⟩ := (mem_filter.mp hx).2; simp [B,k,h]
  have dis : Disjoint M E := by
    apply disjoint_left.mpr; intro x hx he; obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simpa using (mem_filter.mp he).2.1
  have nc : (4:ℝ)*(w+1)≤n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by positivity [show 0<n by omega]
  let q := 1-p; have qp : 0<q := by
    dsimp [q,p]; rw [sub_pos,div_lt_one np]; exact_mod_cast (by omega : 1<n)
  let weight (x : Finset (Fin n)) := p^x.card*q^(n-x.card)
  have bound := sum_le_sum_of_subset_of_nonneg (f := weight) (union_subset ms es)
    (fun x _ _ => by dsimp [weight,p]; positivity)
  rw [sum_union dis] at bound
  have mm : (∑ x∈M,weight x)=((n-A.card:ℕ):ℝ)*(p*q^(n-1)) := by
    dsimp only [M]; rw [sum_image (by intro i _ j _ h; simpa using h)]; simp [weight,card_compl]
  have ee : (∑ x∈E,weight x)=(E.card:ℝ)*(p^2*q^(n-2)) := by
    rw [sum_congr rfl (fun x hx => show weight x=_ from
      congrArg (fun j => p^j*q^(n-j)) (mem_filter.mp hx).2.1)]; simp
  rw [mm,ee] at bound; apply le_trans _ bound
  have yp : (1:ℝ)/3 ≤ q^(n-2) := by
    have powBound := Real.one_sub_inv_le_log_of_pos qp
    have eq : q⁻¹=(n:ℝ)/(n-1) := by dsimp [q,p]; field_simp
    rw [eq] at powBound; have h2 : 0<(n:ℝ)-1 := by linarith [Nat.cast_nonneg w (α := ℝ)]
    have logB : -1≤(n-2:ℕ)*log q := by
      have kn : ((n-2:ℕ):ℝ)=(n:ℝ)-2 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [kn]
      have coef : 0≤(n:ℝ)-2 := by linarith [Nat.cast_nonneg w (α := ℝ)]
      apply le_trans _ (mul_le_mul_of_nonneg_left powBound coef)
      field_simp; linarith
    have e := exp_le_exp.mpr logB; rw [exp_nat_mul,exp_log qp,exp_neg] at e
    rw [← one_div] at e
    have e3 : exp 1<3 := by linarith [exp_one_lt_d9]
    exact (one_div_le_one_div_of_le (exp_pos _) e3.le).trans e
  have one : n-1=n-2+1 := by omega
  rw [one,pow_succ,Nat.cast_sub (show A.card≤n by simpa using card_le_univ A)]
  have nn := pow_pos qp (n-2); have k : (A.card:ℝ)*((n:ℝ)-1-w)≤2*E.card := by
    have h : ((A.card*(n-1-w):ℕ):ℝ)≤(2*E.card:ℕ) := by exact_mod_cast incidence
    simpa [Nat.cast_sub (show w≤n-1 by omega),Nat.cast_sub (show 1≤n by omega)] using h
  have an : (A.card:ℝ)≤n := by exact_mod_cast (show A.card≤n by simpa using card_le_univ A)
  have base : (n:ℝ)^2*(3/8:ℝ) ≤ ((n:ℝ)-A.card)*(n-1)+E.card := by
    have four : 4≤(n:ℝ) := by linarith [Nat.cast_nonneg w (α := ℝ)]
    have d1 := mul_le_mul_of_nonneg_left nc (Nat.cast_nonneg A.card (α := ℝ))
    have d2 := mul_nonneg (sub_nonneg.mpr an) (show 0 ≤ 5*(n:ℝ)-8 by linarith)
    nlinarith only [k,d1,d2]
  have eq : ((n:ℝ)-A.card)*(p*(q^(n-2)*q))+E.card*(p^2*q^(n-2))=
      q^(n-2)*(((n:ℝ)-A.card)*(n-1)+E.card)/(n:ℝ)^2 := by
    let u := q^(n-2); change _*(p*(u*q))+_*(p^2*u)=u*_/(_^2)
    dsimp only [q,p]; field_simp
  rw [eq]; apply (le_div_iff₀ (sq_pos_of_pos np)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left base nn.le,
    mul_le_mul_of_nonneg_right yp (sq_nonneg (n:ℝ))]


end MathlibExt.Complexity
