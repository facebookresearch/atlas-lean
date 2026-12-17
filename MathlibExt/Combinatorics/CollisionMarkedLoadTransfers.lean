/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Collision changes marking single-key transfers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, collisions among stored keys, pp. 66–67. Vadhan counts collisions in a static directory.
The marked transfer inverse and its residual equal-load ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CollisionMarkedLoadTransfers
open Finset

/-- **Collision change when one key is moved.** From a nonempty bucket of load $a$
remove one key and insert it into a different bucket of load $b$. Previously the key
participated in $a-1$ unordered collisions, and afterward it participates in $b$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, collisions among stored keys, pp. 66–67. Vadhan counts same-address key pairs. This
signed one-transfer charge is used for the marked measurement. -/
def charge (a b : ℝ) := 1+b-a

/-- **Collision marks resolve every unequal-load pair and leave only equal-load flows.**
At most one ordered transfer occurs between distinct finite buckets; the initial loads are
known. Compare two rate tables with zero diagonal. Observe unordered moved-pair masses, the
same pair masses weighted by the change in collision count, and each bucket's mean net inflow.
Equal readings are equivalent to a skew difference supported within equal-load classes with
zero row sums. On unequal loads there is an explicit directional inverse. On three buckets, the
cyclic table with mass $1/3$ on each step $i\to i+1$ and its reverse are distinct, yet have the same
unordered pair masses and the same net inflows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, collisions among stored keys, pp. 66–67. Vadhan analyzes static hash collisions. The
weighted event readout and its directional ambiguity are proved here. -/
theorem fibers {I : Type*} [Fintype I] (L : I → ℝ) (W V : I → I → ℝ)
    (diag : ∀ i, W i i = 0 ∧ V i i = 0) :
    let obs := fun (T : I → I → ℝ) i j ↦ (T i j+T j i,
      T i j*charge (L i) (L j)+T j i*charge (L j) (L i))
    let net := fun (T : I → I → ℝ) i ↦ ∑ j,(T j i-T i j)
    let d := fun i j ↦ W i j-V i j
    ((obs W=obs V ∧ net W=net V) ↔ (∀ i j,d i j= -d j i) ∧
      (∀ i j,L i≠L j → d i j=0) ∧ ∀ i,(∑ j,d i j)=0) ∧
      (∀ i j,L i≠L j → W i j=((obs W i j).2-charge (L j) (L i)*(obs W i j).1)/(2*(L j-L i))) ∧
      (let f := fun i j : Fin 3 ↦ if j=i+1 then (1/3:ℝ) else 0
       let g := fun i j ↦ f j i
       f 0 1≠g 0 1 ∧ (∀ i j,f i j+f j i=g i j+g j i) ∧
         ∀ i,(∑ j,(f j i-f i j))=∑ j,(g j i-g i j)) := by
  classical
  intro obs net d
  have balance i : net W i-net V i=∑ j,(d j i-d i j) := by
    dsimp [net,d]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
  have inv (T : I → I → ℝ) i j (ne : L i≠L j) :
      T i j=((obs T i j).2-charge (L j) (L i)*(obs T i j).1)/(2*(L j-L i)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne.symm))).mpr
    dsimp [obs,charge]; ring
  refine ⟨⟨?_,?_⟩,inv W,?_⟩
  · rintro ⟨h,k⟩; have skew i j : d i j= -d j i := by
      by_cases ij : i=j; · subst j; simp [d,(diag i).1,(diag i).2]
      have s := congrArg Prod.fst (congrFun (congrFun h i) j); dsimp [obs] at s; dsimp [d]; linarith
    refine ⟨skew,fun i j n ↦ sub_eq_zero.mpr (by rw [inv W i j n,h,← inv V i j n]),?_⟩
    intro i; have e := balance i; rw [k,sub_self] at e
    have f j : d j i-d i j= -(d i j)-d i j := by rw [skew j i]
    simp_rw [f,sum_sub_distrib,sum_neg_distrib] at e; linarith
  · rintro ⟨skew,supp,zero⟩; constructor
    · funext i j; apply Prod.ext
      · have z := skew i j; dsimp [obs,d] at *; linarith only [z]
      · by_cases l : L i=L j
        · have z := skew i j; dsimp [obs,charge,d] at *; rw [l]; linear_combination z
        · have a := sub_eq_zero.mp (supp i j l); have b := sub_eq_zero.mp (supp j i (Ne.symm l))
          dsimp only [obs]; rw [a,b]
    · funext i; have f j : d j i-d i j= -(d i j)-d i j := by rw [skew j i]
      have h := balance i; simp_rw [f,sum_sub_distrib,sum_neg_distrib,zero] at h; linarith
  · intro f g; refine ⟨by norm_num [f,g],fun i j ↦ add_comm ..,?_⟩
    intro i; fin_cases i <;> norm_num [f,g,Fin.sum_univ_succ]

end MathlibExt.Combinatorics.CollisionMarkedLoadTransfers
