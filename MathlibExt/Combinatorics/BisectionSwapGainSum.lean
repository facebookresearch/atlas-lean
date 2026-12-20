/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Local exchange certificates for balanced cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan averages over unrestricted random
vertex colors. Here the bisection size stays fixed, and the guarantee follows from deterministic
local exchanges, not independent coloring.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BisectionSwapGainSum
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- **Cut contribution.** A weighted edge contributes precisely when its endpoint bits
differ. Summing over edge identities counts parallel edges separately. Loops are excluded
from the subsequent local-exchange count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan defines a crossing-edge score. The
weighted summand here is used for exchanges at fixed part sizes. -/
def pay (w : ℝ) (i j : Bool) := if i=j then 0 else w

/-- **Opposite-side exchange gain.** Reverse the colors of a specified pair of vertices
and subtract the original total. When their original bits differ this keeps both part sizes
unchanged. The finite graph is represented by its edge endpoints and real weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. The book samples a cut with independent
vertex bits. This gain compares two fixed-size cuts instead. -/
noncomputable def gain (a b : E → V) (w : E → ℝ) (s : V → Bool) (u v : V) :=
  let flip := fun i ↦ if i=u ∨ i=v then !(s i) else s i
  ∑ e,(pay (w e) (flip (a e)) (flip (b e))-pay (w e) (s (a e)) (s (b e)))

/-- **Sum of all exchange gains in a bisection.** Take a finite graph given by edge endpoints
with real weights (signed weights and parallel edges allowed) and no loops, and a two-colouring
of its finite vertex set with exactly $m$ vertices of each colour. Write $W$ for the total edge
weight and $C$ for the cut weight, the total weight of the edges whose endpoints get different
colours. The sum of the exchange gains over all pairs made of one vertex of each colour is
$2(mW-(2m-1)C)$. If no such exchange has positive gain, then $mW\le(2m-1)C$, with equality if
and only if every such exchange has zero gain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan proves a random unrestricted cut
crosses half the edges in expectation. This fixed-size deterministic swap certificate and
equality condition are local. -/
theorem certificate (a b : E → V) (w : E → ℝ) (s : V → Bool) (loopless : ∀ e, a e ≠ b e)
    (m : ℕ) (lo : #{v | s v = false} = m) (hi : #{v | s v = true} = m) :
    let L := univ.filter (fun v ↦ s v=false); let H := univ.filter (fun v ↦ s v=true)
    let cut := ∑ e,pay (w e) (s (a e)) (s (b e)); let all := ∑ e,w e
    (∑ u ∈ L,∑ v ∈ H,gain a b w s u v)=2*(m*all-(2*(m:ℝ)-1)*cut) ∧
      ((∀ u ∈ L,∀ v ∈ H,gain a b w s u v ≤ 0) → m*all ≤ (2*(m:ℝ)-1)*cut ∧
        (m*all=(2*(m:ℝ)-1)*cut ↔ ∀ u ∈ L,∀ v ∈ H,gain a b w s u v=0)) := by
  classical
  intro L H cut all
  let hit := fun (u v i : V) ↦ if i=u ∨ i=v then (1:ℝ) else 0
  let one := fun (k i : V) ↦ if i=k then (1:ℝ) else 0
  have cnt (S : Finset V) (i : V) : (∑ k ∈ S,one k i)=if i ∈ S then 1 else 0 := by simp [one]
  have decomp u v (lu : u ∈ L) (hv : v ∈ H) i : hit u v i=one u i+one v i := by
    have un := (mem_filter.mp lu).2; have vn := (mem_filter.mp hv).2
    dsimp [hit,one]; split_ifs <;> grind
  have sumHit i : (∑ u ∈ L,∑ v ∈ H,hit u v i)=(m:ℝ) := by
    simp_rw [sum_congr rfl (fun u lu ↦ sum_congr rfl (fun v hv ↦ decomp u v lu hv i))]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,cnt,lo,hi,L,H,
      mem_filter,mem_univ,true_and]
    cases s i <;> simp
  have sumBoth i j (ne : i ≠ j) : (∑ u ∈ L,∑ v ∈ H,hit u v i*hit u v j)=
      if s i=s j then 0 else 1 := by
    have prod u v (lu : u ∈ L) (hv : v ∈ H) : hit u v i*hit u v j=
        one u i*one v j+one v i*one u j := by
      rw [decomp u v lu hv,decomp u v lu hv]; dsimp [one]; split_ifs <;> grind
    rw [sum_congr rfl (fun u lu ↦ sum_congr rfl (fun v hv ↦ prod u v lu hv))]
    simp only [sum_add_distrib,← mul_sum,← sum_mul,cnt,L,H,mem_filter,mem_univ,true_and]
    cases s i <;> cases s j <;> simp
  have per (e : E) (u v : V) :
      let f := fun i ↦ if i=u ∨ i=v then !(s i) else s i
      pay (w e) (f (a e)) (f (b e))-pay (w e) (s (a e)) (s (b e))=
        (w e-2*pay (w e) (s (a e)) (s (b e)))*
        (hit u v (a e)+hit u v (b e)-2*(hit u v (a e)*hit u v (b e))) := by
    intro f
    rcases Bool.dichotomy (s (a e)) with l|l <;> rcases Bool.dichotomy (s (b e)) with r|r <;>
      by_cases h : a e=u ∨ a e=v <;> by_cases k : b e=u ∨ b e=v <;>
        norm_num [f,pay,hit,h,k,l,r] <;> ring
  have eq : (∑ u ∈ L,∑ v ∈ H,gain a b w s u v)=2*(m*all-(2*(m:ℝ)-1)*cut) := by
    unfold gain; simp_rw [per]; rw [sum_comm]; simp_rw [sum_comm (s := L) (t := univ)]
    rw [sum_comm]
    dsimp [all,cut]; rw [mul_sum,mul_sum,mul_sub,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _; rw [sum_comm (s := H) (t := L)]
    simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,sumHit,sumBoth _ _ (loopless e)]
    by_cases h : s (a e)=s (b e) <;> simp [pay,h] <;> ring
  refine ⟨eq,?_⟩; intro localOpt
  have n : (∑ u ∈ L, ∑ v ∈ H,gain a b w s u v) ≤ 0 :=
    sum_nonpos fun u hu ↦ sum_nonpos (localOpt u hu)
  refine ⟨by linarith,⟨?_,?_⟩⟩
  · intro e u hu v hv; have zero : (∑ u ∈ L,∑ v ∈ H,gain a b w s u v)=0 := by linarith
    have row := (sum_eq_zero_iff_of_nonpos (fun u hu ↦ sum_nonpos (localOpt u hu))).mp zero u hu
    exact (sum_eq_zero_iff_of_nonpos (localOpt u hu)).mp row v hv
  · intro z
    have e : (∑ u ∈ L,∑ v ∈ H,gain a b w s u v)=0 := sum_eq_zero fun u hu ↦ sum_eq_zero (z u hu)
    linarith

end MathlibExt.Combinatorics.BisectionSwapGainSum
