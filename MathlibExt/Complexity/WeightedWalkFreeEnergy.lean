/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **A positive eigenvector tilt maximizes stationary path entropy plus edge reward.**
Let a finite nonnegative edge table have positive left and right eigenvectors at $r>0$.
The transition probability from $i$ to $j$ proportional to $A_{ij}h_j/h_i$ has invariant
weights proportional to $l_i h_i$. Among stationary chains using only allowed edges, the
maximum of entropy rate plus mean log edge weight is $\log r$. The deficit equals the
stationary average of row divergences from the tilted chain. Equality means exactly that
the transitions agree in each visited state; unvisited rows need not agree.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.49, p. 320, introduces the finite entropy functional. The
constrained stationary-walk variational identity and equality criterion are proved here. -/
theorem weighted_walk_free_energy {I : Type*} [Fintype I] [Nonempty I] (A : I → I → ℝ)
    (nn : ∀ i j, 0 ≤ A i j) (r : ℝ) (pr : 0 < r) (l h : I → ℝ)
    (pl : ∀ i, 0 < l i) (ph : ∀ i, 0 < h i)
    (left : ∀ j, (∑ i, l i * A i j) = r * l j) (right : ∀ i, (∑ j, A i j * h j) = r * h i) :
    let Z := ∑ i,l i*h i; let piw := fun i => l i*h i/Z
    let K := fun i j => A i j*h j/(r*h i)
    let ok := fun (p : I → ℝ) (T : I → I → ℝ) => (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
      (∀ i j,0≤T i j ∧ (A i j=0 → T i j=0)) ∧ (∀ i,(∑ j,T i j)=1) ∧ ∀ j,(∑ i,p i*T i j)=p j
    let F := fun (p : I → ℝ) (T : I → I → ℝ) => ∑ i,p i*(∑ j,T i j*(log (A i j)-log (T i j)))
    let D := fun (p : I → ℝ) (T : I → I → ℝ) => ∑ i,p i*(∑ j,T i j*log (T i j/K i j))
    ok piw K ∧ F piw K=log r ∧ ∀ p T,ok p T → log r-F p T=D p T ∧ F p T≤log r ∧
      (F p T=log r ↔ ∀ i,0<p i → ∀ j,T i j=K i j) := by
  classical
  intro Z piw K ok F D
  have zpos : 0<Z := sum_pos (fun i _ => mul_pos (pl i) (ph i)) univ_nonempty
  have kn i j : 0≤K i j := div_nonneg (mul_nonneg (nn ..) (ph _).le) (mul_pos pr (ph _)).le
  have vanish i j : K i j=0 ↔ A i j=0 := by simp [K,(ph j).ne',pr.ne',(ph i).ne']
  have rows i : (∑ j,K i j)=1 := by
    dsimp only [K]; rw [←sum_div,right,div_self (mul_pos pr (ph i)).ne']
  have nat : ok piw K := by
    refine ⟨fun i => div_nonneg (mul_pos (pl i) (ph i)).le zpos.le,?_,
      fun i j => ⟨kn ..,(vanish i j).mpr⟩,rows,?_⟩
    · dsimp only [piw]; rw [←sum_div,div_self zpos.ne']
    · intro j; have cell i : piw i*K i j=l i*A i j*(h j/(r*Z)) := by
        dsimp only [piw,K]; field_simp [(ph i).ne',pr.ne',zpos.ne']
      simp_rw [cell,←sum_mul,left]; dsimp only [piw]; field_simp [pr.ne',zpos.ne']
  have account p T (fit : ok p T) : log r-F p T=D p T := by
    have cell i j : T i j*(log (A i j)-log (T i j))+T i j*log (T i j/K i j)=
        T i j*log r+log (h i)*T i j-T i j*log (h j) := by
      by_cases zero : T i j=0
      · simp [zero]
      · have a0 : A i j≠0 := fun e => zero ((fit.2.2.1 i j).2 e)
        rw [log_div zero (fun e => a0 ((vanish ..).mp e))]; dsimp only [K]
        rw [log_div (mul_ne_zero a0 (ph j).ne') (mul_ne_zero pr.ne' (ph i).ne'),
          log_mul a0 (ph j).ne',log_mul pr.ne' (ph i).ne']; ring
    have flat : (∑ i,p i*(∑ j,T i j*log (h j)))=∑ i,p i*log (h i) := by
      simp_rw [mul_sum,←mul_assoc]; rw [sum_comm]; simp_rw [←sum_mul,fit.2.2.2.2]
    have ledger : F p T+D p T=log r := by
      dsimp only [F,D]; rw [←sum_add_distrib]; simp_rw [←mul_add,←sum_add_distrib,cell,
        sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,fit.2.2.2.1,mul_one,one_mul]
      simp_rw [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,flat,←sum_mul,fit.2.1,one_mul]; ring
    linarith only [ledger]
  have same : D piw K=0 := by
    have zero i j : K i j*log (K i j/K i j)=0 := by by_cases z : K i j=0 <;> simp [z]
    dsimp only [D]; simp only [zero,sum_const_zero,mul_zero]
  refine ⟨nat,by linarith only [account piw K nat,same],?_⟩; intro p T fit
  let g := fun i j => T i j*log (T i j/K i j)-(T i j-K i j)
  have point i j : 0≤g i j ∧ (g i j=0 ↔ T i j=K i j) := by
    by_cases z : K i j=0
    · have t := (fit.2.2.1 i j).2 ((vanish ..).mp z); simp [g,z,t]
    · have pp := lt_of_le_of_ne (kn i j) (Ne.symm z); have div := div_nonneg (fit.2.2.1 i j).1 pp.le
      have e : K i j*(T i j/K i j)=T i j := by field_simp
      have low := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log div) pp.le
      simp only [mul_sub,mul_one,←mul_assoc,e] at low; refine ⟨sub_nonneg.mpr low,⟨?_,?_⟩⟩
      · intro eq; by_contra ne
        have st := mul_lt_mul_of_pos_left (self_sub_one_lt_mul_log div
          (fun v => ne ((div_eq_one_iff_eq z).mp v))) pp
        simp only [mul_sub,mul_one,←mul_assoc,e] at st; exact st.ne (sub_eq_zero.mp eq).symm
      · intro eq; simp [g,eq,z]
  have row i : (∑ j,g i j)=∑ j,T i j*log (T i j/K i j) := by
    dsimp only [g]; simp only [sum_sub_distrib,fit.2.2.2.1,rows,sub_self,sub_zero]
  have eg : (∑ i,p i*(∑ j,g i j))=D p T := by simp only [row,D]
  have n i := sum_nonneg (s := univ) (fun j _ => (point i j).1)
  have low := sum_nonneg (s := univ) (fun i _ => mul_nonneg (fit.1 i) (n i)); rw [eg] at low
  have id := account p T fit; refine ⟨id,by linarith only [id,low],⟨?_,?_⟩⟩
  · intro eq i pp j; have zero : (∑ i,p i*(∑ j,g i j))=0 := by rw [eg,←id,eq,sub_self]
    have v := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (fit.1 i) (n i))).mp zero i
      (mem_univ _)
    exact (point i j).2.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => (point i j).1)).mp
      ((mul_eq_zero.mp v).resolve_left pp.ne') j (mem_univ _))
  · intro eq; have zero : (∑ i,p i*(∑ j,g i j))=0 := sum_eq_zero fun i _ => by
      by_cases z : p i=0; · simp [z]
      have pp := lt_of_le_of_ne (fit.1 i) (Ne.symm z)
      rw [sum_eq_zero (fun j _ => (point i j).2.mpr (eq i pp j)),mul_zero]
    linarith only [zero,eg,id]

end MathlibExt.Probability
