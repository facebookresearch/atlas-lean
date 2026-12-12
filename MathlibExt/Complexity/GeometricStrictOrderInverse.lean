/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A strict finish permutation identifies heterogeneous geometric clock odds.**
Run three independent geometric clocks and discard ties. With failure odds $u_i$, the
strict order whose middle and last labels are $j,k$ has weight proportional to
$u_j u_k^2/(1+u_j+u_k)$. Indeed summing over the leading time and then over two strictly
positive gaps gives a common factor times $r_jr_k^2/((1-r_jr_k)(1-r_k))$, where
$r_i=u_i/(1+u_i)$. Equality of the normalized six order frequencies identifies every
positive vector except when both candidates are constant. For a constant vector the
common failure odds can vary without changing the observation.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up a positive probability distribution on a
finite space. Recovery of heterogeneous geometric clock rates from strict order alone is proved
here. -/
theorem geometric_strict_order_inverse (u v : Fin 3 → ℝ) (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i) :
    let W := fun (p : Fin 3 → ℝ) i j => p i*(p j)^2/(1+p i+p j)
    let Z := fun p => ∑ i,∑ j∈univ.erase i,W p i j
    let H := fun p i j => W p i j/Z p
    let r := fun i => u i/(1+u i)
    (∀ j k,(∑' a : ℕ,∑' b : ℕ,(r j*r k)^a*(r k)^b*(r j*(r k)^2))=W u j k) ∧
      ((∀ i j,i≠j → H u i j=H v i j) ↔ u=v ∨ ((∀ i j,u i=u j) ∧ ∀ i j,v i=v j)) := by
  classical
  intro W Z H r
  have pos (p : Fin 3 → ℝ) (pp : ∀ i,0<p i) i j : 0<W p i j := by
    dsimp only [W]; exact div_pos (mul_pos (pp i) (sq_pos_of_pos (pp j)))
      (by linarith only [pp i,pp j])
  have norm p (pp : ∀ i,0<p i) : 0<Z p := by
    apply sum_pos _ univ_nonempty; intro i _; apply sum_pos (fun j _ => pos _ pp i j)
    apply card_pos.mp; rw [card_erase_of_mem (mem_univ i)]; norm_num
  have sym p i j : W p i j*p i=W p j i*p j := by
    dsimp only [W]; rw [show 1+p j+p i=1+p i+p j by ring]; ring
  have geom j k : (∑' a : ℕ,∑' b : ℕ,(r j*r k)^a*(r k)^b*(r j*(r k)^2))=W u j k := by
    have pr i : 0<r i := div_pos (pu i) (by linarith only [pu i])
    have small i : r i<1 := (div_lt_one (by linarith only [pu i])).mpr (by linarith)
    have a := tsum_geometric_of_lt_one (pr k).le (small k)
    have lt : r j*r k<1 := (mul_lt_of_lt_one_right (pr j) (small k)).trans (small j)
    have b := tsum_geometric_of_lt_one (mul_pos (pr j) (pr k)).le lt
    have inner (n : ℕ) : (∑' l : ℕ,(r j*r k)^n*(r k)^l*(r j*(r k)^2))=
        (r j*r k)^n*((1-r k)⁻¹*(r j*(r k)^2)) := by
      rw [tsum_mul_right,tsum_mul_left,a,mul_assoc]
    simp_rw [inner]; rw [tsum_mul_right,b]
    have d1 : 0<1+u j := by linarith only [pu j]
    have d2 : 0<1+u k := by linarith only [pu k]
    have d3 : 0<1+u j+u k := by linarith only [pu j,pu k]
    have x : 1-r j*r k=(1+u j+u k)/((1+u j)*(1+u k)) := by
      dsimp only [r]; field_simp [d1.ne',d2.ne']; ring
    have y : 1-r k=1/(1+u k) := by dsimp only [r]; field_simp [d2.ne']; ring
    rw [x,y,inv_div,inv_div]; dsimp only [W,r]; field_simp [d1.ne',d2.ne',d3.ne']
  refine ⟨geom,?_⟩
  constructor
  · intro obs; let h := Z v/Z u; have ph : 0<h := div_pos (norm _ pv) (norm _ pu)
    have cells i j (ij : i≠j) : W v i j=h*W u i j := by
      have z := (div_eq_div_iff (norm _ pu).ne' (norm _ pv).ne').mp (obs i j ij)
      dsimp only [h]; field_simp [(norm _ pu).ne']; linarith only [z]
    let t := v 0/u 0; have pt : 0<t := div_pos (pv 0) (pu 0)
    have scaled i : v i=t*u i := by
      dsimp only [t]; field_simp [(pu 0).ne']; by_cases eq : i=0; · rw [eq]
      have z := sym v i 0; rw [cells i 0 eq,cells 0 i (Ne.symm eq)] at z
      apply mul_left_cancel₀ (mul_pos ph (pos _ pu i 0)).ne'
      linear_combination u 0*z-h*v 0*sym u i 0
    have lin i j (ij : i≠j) : t^3*(1+u i+u j)=h*(1+t*u i+t*u j) := by
      have z := cells i j ij; dsimp only [W] at z; rw [scaled i,scaled j] at z
      have a : 0<1+u i+u j := by linarith only [pu i,pu j]
      have b : 0<1+t*u i+t*u j := by nlinarith only [mul_pos pt (pu i),mul_pos pt (pu j)]
      field_simp [a.ne',b.ne'] at z
      apply mul_right_cancel₀ (mul_pos (pu i) (sq_pos_of_pos (pu j))).ne'
      linear_combination z
    by_cases flat : ∀ i j,u i=u j
    · exact Or.inr ⟨flat,fun i j => by rw [scaled i,scaled j,flat i j]⟩
    · push Not at flat; obtain ⟨i,j,diff⟩ := flat; have ij : i≠j := by rintro rfl; exact diff rfl
      obtain ⟨k,hk⟩ : ((univ.erase i).erase j).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,mem_univ _⟩),card_erase_of_mem (mem_univ i)]
        norm_num
      have l := lin i k (Ne.symm (ne_of_mem_erase (mem_of_mem_erase hk)))
      have r := lin j k (Ne.symm (ne_of_mem_erase hk))
      have eq : t^3=h*t := by apply mul_right_cancel₀ (sub_ne_zero.mpr diff); linear_combination l-r
      have eq' : t^3=h := by linear_combination l-(u i+u k)*eq
      have one : t=1 := by apply mul_left_cancel₀ ph.ne'; linarith only [eq,eq']
      exact Or.inl (funext fun i => by rw [scaled i,one,one_mul])
  · rintro (rfl|⟨a,b⟩); · exact fun _ _ _ => rfl
    have flat p (pp : ∀ i,0<p i) (const : ∀ i j,p i=p j) i j : H p i j=1/6 := by
      let c := W p 0 0; have w i j : W p i j=c := by dsimp only [W,c]; rw [const i 0,const j 0]
      have z : Z p=6*c := by
        dsimp only [Z]; simp_rw [w,sum_const,card_erase_of_mem (mem_univ _),card_univ]
        norm_num; ring
      have cp : 0<c := pos p pp 0 0
      dsimp only [H]; rw [w,z]; field_simp [cp.ne']
    exact fun i j _ => (flat _ pu a i j).trans (flat _ pv b i j).symm

end MathlibExt.Probability
