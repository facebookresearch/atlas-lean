/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset Filter Topology

/-- **Geometric smoothing can repair stochastic order exactly under strict prefix slack.**
Begin at the first threshold where two finite integer CDFs differ, oriented so the
first difference is positive. Adding the same independent one-sided geometric noise
multiplies its discounted CDF-difference prefixes by $1-t$, where $t<1$ is the survival
factor. Some factor repairs the order exactly when every unweighted prefix sum is
strictly positive. In that case the repairing factors form an upper interval with an
attained least element. Beyond the last threshold the tail retains its sign.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, compares finite laws by their event
probabilities. The one-sided geometric smoothing criterion is proved here. -/
theorem geometric_order_repair_cutoff (N : ℕ) (d : ℕ → ℝ) (first : 0 < d 0) :
    let F := fun t : ℝ => Nat.rec (motive := fun _ => ℝ) (d 0) (fun k z => d (k+1)+t*z)
    let good := fun t => ∀ k≤N,0≤F t k
    ((∃ t∈Ico (0:ℝ) 1,good t) ↔ ∀ k≤N,0<∑ j∈range (k+1),d j) ∧
      ((∃ t∈Ico (0:ℝ) 1,good t) → ∃! a,a∈Ico (0:ℝ) 1 ∧ ∀ t∈Ico (0:ℝ) 1,good t ↔ a≤t) := by
  intro F good
  have add t k : F t (k+1)=d (k+1)+t*F t k := rfl
  have one k : F 1 k=∑ j∈range (k+1),d j := by
    induction k with
    | zero => simp [F]
    | succ k ih => rw [add,sum_range_succ,ih]; ring
  have cont k : Continuous (fun t => F t k) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih => exact continuous_const.add (continuous_id.mul ih)
  have grow s t (ps : 0≤s) (st : s≤t) (ok : good s) k (hk : k≤N) :
      F s k≤F t k ∧ (s<t → 0<k → F s k<F t k) := by
    induction k with
    | zero => exact ⟨le_rfl,fun _ h => (Nat.lt_irrefl _ h).elim⟩
    | succ k ih =>
      have h := ih (by omega); have p := ok k (by omega); have pt := ps.trans st
      rw [add,add]; have a := mul_nonneg (sub_nonneg.mpr st) p
      refine ⟨by nlinarith only [a,mul_nonneg pt (sub_nonneg.mpr h.1)],?_⟩
      intro lt _; cases k with
      | zero => change d 1+s*d 0<d 1+t*d 0; linarith only [mul_lt_mul_of_pos_right lt first]
      | succ k =>
        have strict := mul_pos (ps.trans_lt lt) (sub_pos.mpr (h.2 lt (Nat.zero_lt_succ _)))
        nlinarith only [strict,mul_nonneg (sub_nonneg.mpr st) p]
  have closed : IsClosed {t : ℝ | good t} := by
    have eq : {t : ℝ | good t}=⋂ i : Fin (N+1),{t | 0≤F t i.val} := by
      ext t; simp only [mem_ofPred_eq,mem_iInter]; constructor
      · exact fun e i => e i.val (by omega)
      · exact fun e k h => e ⟨k,by omega⟩
    rw [eq]; exact isClosed_iInter fun i => isClosed_le continuous_const (cont i.val)
  constructor
  · constructor
    · rintro ⟨t,ht,h⟩ k hk; rw [←one]; cases k with
      | zero => exact first
      | succ k => exact (h _ hk).trans_lt ((grow t 1 ht.1 ht.2.le h _ hk).2 ht.2 (by omega))
    · intro slack
      have around (i : Fin (N+1)) : ∀ᶠ t in 𝓝[<] (1:ℝ),0<F t i.val :=
        by
        have h : 0<F 1 i.val := by rw [one]; exact slack _ (by omega)
        exact ((cont i.val).continuousAt.continuousWithinAt).eventually (lt_mem_nhds h)
      have all := eventually_all.mpr around
      have pos : ∀ᶠ t in 𝓝[<] (1:ℝ),0<t :=
        (lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
      obtain ⟨t,⟨pt,lt⟩,h⟩ := ((all.and pos).and self_mem_nhdsWithin).exists
      exact ⟨t,⟨lt.le,h⟩,fun k hk => (pt ⟨k,by omega⟩).le⟩
  · rintro ⟨u,hu,gu⟩; let S := Icc (0:ℝ) 1 ∩ {t | good t}
    have compact : IsCompact S := isCompact_Icc.inter_right closed
    obtain ⟨a,ha,least⟩ := compact.exists_isMinOn ⟨u,⟨⟨hu.1,hu.2.le⟩,gu⟩⟩ continuousOn_id
    have as : a≤u := least (show u∈S from ⟨⟨hu.1,hu.2.le⟩,gu⟩)
    have ah : a∈Ico (0:ℝ) 1 := ⟨ha.1.1,as.trans_lt hu.2⟩
    have rule t (ht : t∈Ico (0:ℝ) 1) : good t ↔ a≤t := by
      constructor
      · intro h; exact least (show t∈S from ⟨⟨ht.1,ht.2.le⟩,h⟩)
      · intro h k hk; exact (ha.2 k hk).trans ((grow _ _ ah.1 h ha.2 k hk).1)
    refine ⟨a,⟨ah,rule⟩,?_⟩; rintro b ⟨hb,eq⟩
    exact le_antisymm ((eq a ah).mp ha.2) ((rule b hb).mp ((eq b hb).mpr le_rfl))

end MathlibExt.Probability
