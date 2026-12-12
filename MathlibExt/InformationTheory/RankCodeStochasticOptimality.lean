/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Fin

namespace InformationTheory

open Finset

/-- **Stochastic optimality of binary rank coding.** For a finite source ordered by decreasing
probability, one injective binary-word encoder attains the largest probability of finishing
within $k$ bits simultaneously at every cutoff $k$. Symbol $i$, indexed from zero, receives
a word of length $\lfloor\log_2(i+1)\rfloor$. Competitors need not be prefix-free.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §10.1, Theorem 10.2(1)–(2), (10.1), pp. 198–199, finite-source version.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem rank_code_stochastic_optimality {N : ℕ} (p : PMF (Fin N)) (hp : Antitone p) :
    ∃ r : Fin N ↪ List Bool, (∀ i, (r i).length = Nat.log 2 (i.val+1)) ∧
      ∀ (f : Fin N ↪ List Bool) (k : ℕ),
        (∑ i with (f i).length ≤ k, p i) ≤ ∑ i with (r i).length ≤ k, p i := by
  classical
  let l := fun i : Fin N => Nat.log 2 (i.val+1)
  let e := fun k : ℕ => Fintype.equivFinOfCardEq (show Fintype.card (Fin k → Bool) = 2^k by simp)
  let val := fun w : List Bool => 2^w.length + ((e w.length) w.get).val
  have enc (i : Fin N) : ∃ w : List Bool, w.length = l i ∧ val w = i.val+1 := by
    have lo : 2^(l i) ≤ i.val+1 := Nat.pow_log_le_self _ (Nat.succ_ne_zero _)
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (i.val+1)
    change i.val+1 < 2^(l i+1) at hi; rw [pow_succ] at hi
    let j : Fin (2^l i) := ⟨i.val+1-2^l i,by omega⟩
    let w := List.equivSigmaTuple.symm (Sigma.mk (l i) ((e (l i)).symm j))
    have hw : List.equivSigmaTuple w = _ := List.equivSigmaTuple.apply_symm_apply _
    refine ⟨w, congrArg Sigma.fst hw, ?_⟩
    let read := fun s : (Σ k, Fin k → Bool) => 2^s.1 + ((e s.1) s.2).val
    change read (List.equivSigmaTuple w) = _; rw [hw]; simp [read,j,Nat.add_sub_of_le lo]
  choose r hr hv using enc
  have inj : Function.Injective r := fun i j he => Fin.ext <| Nat.add_right_cancel
    (((hv i).symm.trans (congrArg val he)).trans (hv j))
  refine ⟨⟨r,inj⟩,hr,?_⟩; intro f k
  let S := univ.filter fun i => (f i).length ≤ k
  let T := univ.filter fun i => (r i).length ≤ k
  have size : S.card < 2^(k+1) := by
    let short (i : S) : Σ j : Fin (k+1), Fin j.val → Bool :=
      ⟨⟨(f i.val).length, Nat.lt_succ_of_le (mem_filter.mp i.property).2⟩,(f i.val).get⟩
    have recover (i : S) : List.ofFn (short i).2 = f i.val := List.ofFn_get _
    have injS : Function.Injective short := by
      intro i j h; apply Subtype.ext; apply f.injective
      exact ((recover i).symm.trans (congrArg (fun z => List.ofFn z.2) h)).trans (recover j)
    have hh := Fintype.card_le_of_injective short injS
    simp only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,Fin.sum_univ_eq_sum_range] at hh
    have H := geom_sum_mul_add (1:ℕ) (k+1); norm_num at H; omega
  let E := S.orderEmbOfFin rfl
  have hN : S.card ≤ N := (card_le_univ S).trans_eq (Fintype.card_fin _)
  let idx (j : Fin S.card) := Fin.castLE hN j
  have im (j : Fin S.card) : idx j ∈ T := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; rw [hr]; apply Nat.le_of_lt_succ
    exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.succ_ne_zero _)).mpr
      (show (j.val+1) < 2^(k+1) by omega)
  have below (j : Fin S.card) : idx j ≤ E j := by
    have hh := card_le_card_of_injOn (s := Iic j) (t := Iic (E j)) E
      (fun i hi => mem_Iic.mpr (E.monotone (mem_Iic.mp hi))) E.injective.injOn
    simp only [Fin.card_Iic] at hh; change j.val ≤ (E j).val; omega
  change (∑ i ∈ S,p i) ≤ ∑ i ∈ T,p i
  calc _ = ∑ j, p (E j) := by
         exact (congrArg (fun s : Finset (Fin N) => ∑ i ∈ s, p i)
           (S.map_orderEmbOfFin_univ rfl)).symm.trans (sum_map ..)
       _ ≤ ∑ j, p (idx j) := sum_le_sum fun j _ => hp (below j)
       _ = ∑ i ∈ univ.image idx, p i := (sum_image (Fin.castLE_injective hN).injOn).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun j _ => im j))
         (fun _ _ _ => bot_le)

end InformationTheory
