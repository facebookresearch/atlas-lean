/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Port redundancy in a shared outage experiment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, bipartite neighborhoods, pp. 81–83; §5.3, indexed neighbor maps, pp. 151–152. Vadhan
describes bipartite neighborhoods and indexed neighbor maps. The shared fixed-size outage
experiment and inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FixedSurvivorPortCoverageInverse
open Polynomial Finset
variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R]

/-- **Coverage loss aggregated over a fixed live-port quota.** For each right
vertex give the set of ports that reach it from the chosen coalition. With $k$ globally
surviving port names, sum the number of missed right vertices over every such live set.
Dividing by the number of sets gives the uniform mean when the quota is possible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, bipartite neighborhoods, pp. 81–83; §5.3, indexed neighbor maps, pp. 151–152. Vadhan
describes a neighbor map indexed by ports. The shared survival test and its quota totals are
defined here. -/
def total (N : R → Finset P) (k : ℕ) : ℕ :=
  ∑ S ∈ (univ : Finset P).powersetCard k,(univ.filter (fun b ↦ Disjoint S (N b))).card

/-- **Quota totals identify every port redundancy count.** Two right-vertex
families on the same finite port alphabet have identical aggregate losses for each possible
live quota exactly when the histogram of their support sizes agrees at every size. More
explicitly the quota totals are coefficients of a polynomial, and substituting $X-1$ for
$X$ recovers the histogram of complementary support sizes. Structurally distinct supports
of equal sizes therefore cannot be distinguished by the entire quota profile.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, bipartite neighborhoods, pp. 81–83; §5.3, indexed neighbor maps, pp. 151–152. Vadhan
connects indexed neighbors to subsets of vertices. The generating polynomial and the inverse for
uniform port survival are proved here. -/
theorem invert (N M : R → Finset P) :
    let F := fun T : R → Finset P ↦ ∑ b,(1+X : ℤ[X])^(Fintype.card P-(T b).card)
    (∀ k,(F N).coeff k=(total N k:ℤ)) ∧
      (∀ j,((F N).comp (X-1)).coeff j=
        ((univ.filter (fun b ↦ Fintype.card P-(N b).card=j)).card:ℤ)) ∧
      ((∀ k,k ≤ Fintype.card P → total N k=total M k) ↔
        ∀ j,(univ.filter (fun b ↦ (N b).card=j)).card=
          (univ.filter (fun b ↦ (M b).card=j)).card) := by
  classical
  intro F; let D := Fintype.card P
  have count (T : R → Finset P) k : total T k=∑ b,(D-(T b).card).choose k := by
    dsimp [total]; simp_rw [card_filter]; rw [sum_comm]; apply sum_congr rfl; intro b _
    rw [← card_filter]
    have eq : ((univ : Finset P).powersetCard k).filter (fun S ↦ Disjoint S (T b))=
        ((T b)ᶜ).powersetCard k := by
      ext S; simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
      rw [← subset_compl_iff_disjoint_right]; tauto
    rw [eq,card_powersetCard,card_compl]
  have cf (T : R → Finset P) k : (F T).coeff k=(total T k:ℤ) := by
    rw [count]; dsimp [F,D]; rw [finsetSum_coeff,Nat.cast_sum]; apply sum_congr rfl; intro b _
    rw [add_comm,coeff_X_add_one_pow]
  have recover (T : R → Finset P) j : ((F T).comp (X-1)).coeff j=
      ((univ.filter (fun b ↦ D-(T b).card=j)).card:ℤ) := by
    dsimp [F]; rw [Polynomial.sum_comp]; simp only [pow_comp,add_comp,one_comp,X_comp];
    simp only [show (1:ℤ[X])+(X-1)=X by ring,finsetSum_coeff,coeff_X_pow]
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl; intro b _; split_ifs <;> norm_cast <;> omega
  refine ⟨cf N,recover N,⟨?_,?_⟩⟩
  · intro data; have eq : F N=F M := by
      ext k; rw [cf,cf]; by_cases le : k ≤ D
      · rw [data k le]
      · have zero (T : R → Finset P) : total T k=0 := by
          rw [count]; apply sum_eq_zero; intro b _; apply Nat.choose_eq_zero_of_lt; omega
        rw [zero,zero]
    intro j; by_cases le : j ≤ D
    · have h := recover N (D-j); rw [eq,recover] at h
      have flip (T : R → Finset P) : (univ.filter (fun b ↦ D-(T b).card=D-j))=
          univ.filter (fun b ↦ (T b).card=j) := by
        ext b; have bound : (T b).card ≤ D := card_le_univ _
        simp only [mem_filter,mem_univ,true_and]; omega
      rw [flip,flip] at h; exact_mod_cast h.symm
    · have none (T : R → Finset P) : univ.filter (fun b ↦ (T b).card=j)=∅ := by
        apply filter_false_of_mem; intro b _; have bound : (T b).card ≤ D := card_le_univ _; omega
      rw [none,none]
  · intro same k _; rw [count,count]; let wt := fun j : ℕ ↦ (D-j).choose k
    have group (T : R → Finset P) : (∑ b,wt (T b).card)=
        ∑ j ∈ range (D+1),(univ.filter (fun b ↦ (T b).card=j)).card*wt j := by
      rw [← sum_fiberwise_of_maps_to (t := range (D+1)) (g := fun b ↦ (T b).card)
        (fun b _ ↦ mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)))]
      apply sum_congr rfl; intro j _; apply sum_const_nat
      intro b hb; rw [(mem_filter.mp hb).2]
    change (∑ b,wt (N b).card)=∑ b,wt (M b).card; rw [group,group]; simp_rw [same]

end MathlibExt.Combinatorics.FixedSurvivorPortCoverageInverse
