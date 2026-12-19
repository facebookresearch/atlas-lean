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

/-- **Sharp two-edge congestion certificate for a directed redistribution on a ring.**
On a nonempty cyclic array prescribe the successive changes $b_i$ in signed edge
load, totaling zero. Clockwise capacities $u_i$ and counterclockwise capacities $v_i$
are strictly positive. If $P_i$ is the prefix sum before site $i$, the least common
capacity multiplier is the maximum of $(P_i-P_j)/(u_i+v_j)$ over ordered edge pairs.
At that multiplier all edge loads are unique. A maximizing pair pins both the
clockwise load on its first edge and the counterclockwise load on its second. This
also covers identically zero imbalance, whose optimal loads all vanish.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23, pp. 37–38, asks about distances between finite laws. The
directed ring congestion and the unique optimal edge loads for a balanced difference are proved
here. -/
theorem ring_imbalance_congestion (n : ℕ) (b : ℕ → ℝ) (bal : (∑ j ∈ range (n + 1), b j) = 0)
    (u v : Fin (n + 1) → ℝ) (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i) :
    let P := fun t => ∑ j∈range t,b j
    let price := fun ij : Fin (n+1) × Fin (n+1) => (P ij.1.val-P ij.2.val)/(u ij.1+v ij.2)
    let C := univ.sup' univ_nonempty price
    let good := fun (c : ℝ) (f : ℕ → ℝ) => f (n+1)=f 0 ∧ (∀ j≤n,f (j+1)-f j=b j) ∧
      ∀ i : Fin (n+1), -c*v i≤f i.val ∧ f i.val≤c*u i
    0≤C ∧ (∀ c,(∃ f,good c f) ↔ C≤c) ∧ ∃ i j : Fin (n+1),price (i,j)=C ∧
      ∀ f,good C f ↔ (∀ k≤n+1,f k=C*u i-P i.val+P k) ∧ f i.val=C*u i ∧ f j.val= -C*v j := by
  classical
  intro P price C good
  have next k : P (k+1)=P k+b k := sum_range_succ ..
  have bound i j : P (i:Fin (n+1)).val-P (j:Fin (n+1)).val≤C*(u i+v j) :=
    (div_le_iff₀ (add_pos (pu _) (pv _))).mp (le_sup' price (mem_univ (i,j)))
  obtain ⟨⟨i,j⟩,_,mx⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty price
  change C=(P i.val-P j.val)/(u i+v j) at mx
  have sat := (eq_div_iff (add_pos (pu i) (pv j)).ne').mp mx
  let t := C*u i-P i.val
  have lower k : -C*v k≤t+P (k:Fin (n+1)).val := by dsimp only [t]; linarith only [bound i k]
  have upper k : t+P (k:Fin (n+1)).val≤C*u k := by dsimp only [t]; linarith only [sat,bound k j]
  have pzero : P 0=0 := by simp [P]
  have curve c f (ok : good c f) k (hk : k≤n+1) : f k=f 0+P k := by
    induction k with
    | zero => simp [pzero]
    | succ k ih => rw [next]; linarith only [ih (by omega),ok.2.1 k (by omega)]
  have opt : good C (fun k => t+P k) := by
    refine ⟨by change t+P (n+1)=t+P 0; rw [pzero,show P (n+1)=0 from bal],?_,
      fun k => ⟨lower k,upper k⟩⟩
    intro k _; change t+P (k+1)-(t+P k)=b k; rw [next]; ring
  refine ⟨?_,?_,i,j,mx.symm,?_⟩
  · have z := le_sup' price (mem_univ (i,i)); simpa [price] using z
  · intro c; constructor
    · rintro ⟨f,ok⟩; rw [mx]; apply (div_le_iff₀ (add_pos (pu i) (pv j))).mpr
      linarith only [curve c f ok i.val (by omega),curve c f ok j.val (by omega),
        (ok.2.2 i).2,(ok.2.2 j).1]
    · intro le; refine ⟨fun k => t+P k,opt.1,opt.2.1,fun k => ⟨?_,?_⟩⟩
      · exact (mul_le_mul_of_nonneg_right (neg_le_neg le) (pv k).le).trans (lower k)
      · exact (upper k).trans (mul_le_mul_of_nonneg_right le (pu k).le)
  · intro f; constructor
    · intro ok; have eq : f 0=t := by
        dsimp only [t]
        linarith only [sat,curve C f ok i.val (by omega),curve C f ok j.val (by omega),
          (ok.2.2 i).2,(ok.2.2 j).1]
      have all k (hk : k≤n+1) : f k=t+P k := (curve C f ok k hk).trans (congrArg (·+P k) eq)
      refine ⟨all,?_,?_⟩ <;> rw [all _ (by omega)] <;> dsimp only [t] <;> linarith only [sat]
    · rintro ⟨all,_,_⟩; refine ⟨by rw [all _ le_rfl,all _ (by omega)]; exact opt.1,?_,?_⟩
      · intro k hk; rw [all _ (by omega),all _ (by omega)]; exact opt.2.1 _ hk
      · intro k; rw [all _ (by omega)]; exact opt.2.2 k

end MathlibExt.Probability
