/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Efficient weights for nested threshold readings of one ordinal observation.**
A finite ordered category has positive probabilities $p_i$ and local scores $s_i$ of mean
zero. Read all upper-tail bits of this one observation and center each bit at its own
mean. Among their linear combinations with unit local response, the smallest variance is
$1/I$, where $I=\sum_i p_i s_i^2>0$. The unique adjacent-threshold coefficients are
$(s_{j+1}-s_j)/I$. The excess variance is exactly the mean squared deviation of the
combined reading from $s_i/I$. No independence of the nested bits is assumed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Chapter 29, p. 575 (Fisher information in estimation).
Proved here: the efficient threshold weights, their uniqueness and the variance penalty.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem nested_threshold_score_weights (n : ℕ) (p s : ℕ → ℝ) (pp : ∀ i ≤ n, 0 < p i)
    (mass : ∑ i ∈ range (n + 1), p i = 1) (cen : ∑ i ∈ range (n + 1), p i * s i = 0)
    (pos : 0 < ∑ i ∈ range (n + 1), p i * s i ^ 2) :
    let E := fun (f : ℕ → ℝ) => ∑ i ∈ range (n+1),p i*f i
    let I := E (fun i => s i^2)
    let bit := fun j i : ℕ => if j < i then (1:ℝ) else 0
    let H := fun (a : ℕ → ℝ) i => ∑ j ∈ range n,a j*(bit j i-E (bit j))
    let opt := fun j => (s (j+1)-s j)/I
    (∀ i≤n,H opt i=s i/I) ∧ E (fun i => s i*H opt i)=1 ∧
      ∀ a,E (fun i => s i*H a i)=1 → E (H a)=0 ∧
      E (fun i => H a i^2)=1/I+E (fun i => (H a i-s i/I)^2) ∧
      (E (fun i => H a i^2)≤1/I ↔ ∀ j<n,a j=opt j) := by
  classical
  intro E I bit H opt; have ip : 0<I := pos
  have mean a : E (H a)=0 := by
    dsimp only [H,E]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_eq_zero; intro j _
    have pt i : p i*(a j*(bit j i-E (bit j)))=a j*(p i*bit j i)-a j*E (bit j)*p i := by ring
    change (∑ i ∈ range (n+1),p i*(a j*(bit j i-E (bit j))))=0
    simp_rw [pt,sum_sub_distrib,←mul_sum,mass]; change a j*E (bit j)-_=0; ring
  have step a i (hi : i<n) : H a (i+1)-H a i=a i := by
    dsimp only [H]; rw [←sum_sub_distrib]
    have pt j : a j*(bit j (i+1)-E (bit j))-a j*(bit j i-E (bit j))=
        if j=i then a i else 0 := by
      dsimp only [bit]; split_ifs <;> first | omega | subst_vars; ring
    simp_rw [pt]; simp [hi]
  have diff i (hi : i≤n) : H opt i-s i/I=H opt 0-s 0/I := by
    induction i with
    | zero => rfl
    | succ i ih => have e := step opt i (by omega); dsimp only [opt] at e
                   rw [sub_div] at e; linarith only [e,ih (by omega)]
  have cs : H opt 0-s 0/I=0 := by
    have eq := sum_congr (rfl : range (n+1)=range (n+1)) fun i hi =>
      congrArg (p i*·) (diff i (by simpa using hi))
    simp_rw [mul_sub,←mul_div_assoc,sum_sub_distrib,←sum_div,←sum_mul,
      mass,cen,zero_div,sub_zero,one_mul] at eq
    exact eq.symm.trans (mean opt)
  have repr i (hi : i≤n) := sub_eq_zero.mp ((diff i hi).trans cs)
  have norm : E (fun i => s i*H opt i)=1 := by
    dsimp only [E]; calc _ = (∑ i ∈ range (n+1),p i*s i^2)/I := by
                           rw [sum_div]; exact sum_congr rfl fun i hi => by
                             rw [repr i (by simpa using hi)]; ring
                         _ = 1 := div_self ip.ne'
  refine ⟨repr,norm,?_⟩; intro a cal
  let V := E (fun i => (H a i-s i/I)^2)
  have gap : E (fun i => H a i^2)=1/I+V := by
    have pt i : p i*(H a i-s i/I)^2=p i*H a i^2-(2/I)*(p i*(s i*H a i))+(p i*s i^2)/I^2 := by ring
    dsimp only [V,E]; simp_rw [pt,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_div]
    change _=1/I+(_-(2/I)*E (fun i => s i*H a i)+I/I^2); rw [cal]; field_simp; ring
  refine ⟨mean a,gap,⟨?_,?_⟩⟩
  · intro best
    have point i (hi : i≤n) : H a i=s i/I := by
      have pn i (h : i∈range (n+1)) :=
        mul_nonneg (pp i (by simpa using h)).le (sq_nonneg (H a i-s i/I))
      have zero : V=0 := le_antisymm (by linarith only [best,gap]) (sum_nonneg pn)
      have z := (sum_eq_zero_iff_of_nonneg pn).mp zero i (mem_range_succ_iff.mpr hi)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pp i hi).ne'))
    intro j hj; rw [←step a j hj,point _ (by omega),point _ (by omega)]; dsimp only [opt]; ring
  · intro same
    have h i : H a i=H opt i := sum_congr rfl fun j hj => by rw [same j (mem_range.mp hj)]
    have zero : V=0 := sum_eq_zero fun i hi => by
      change p i*(H a i-s i/I)^2=0; rw [h,repr i (by simpa using hi)]; ring
    rw [gap,zero,add_zero]

end InformationTheory
