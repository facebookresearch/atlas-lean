/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny
public import MathlibExt.GameTheory.SocialChoice.GreedyManipulation
public import MathlibExt.GameTheory.SocialChoice.KemenyAgreement
import Mathlib.Algebra.BigOperators.Fin

/-!
# From a computed list to a Kemeny social order

On complete ballots the bounded candidate IDs carry strict total orders. Their
social-choice Kendall distances count the same discordant pairs as the raw inversion
API. Every competing strict order has a complete-list representative, so the returned
list gives a Kemeny ranking even against arbitrary strict-order competitors.
-/

public section
namespace Cslib.Algorithms.Lean.Kemeny
open Finset Online.ListUpdate MathlibExt.GameTheory.SocialChoice MathlibExt.Order
open MetaMathlibExt.Complexity.NPComplete.KemenyScore
variable {m : ℕ}

private theorem contains {l : List ℕ} (h : l.Perm (List.range m)) (i : Fin m) : i.val ∈ l :=
  h.mem_iff.mpr (List.mem_range.mpr i.isLt)

/-- **Strict social order of a candidate permutation.** For a permutation `l` of
`List.range m` (witnessed by `h`), `strictOrder l h` is the strict total order on `Fin m` that
ranks `a` above `b` exactly when `a` comes before `b` in `l`.

Source: `StableMechanism.rankOrder`, instantiated by the injective list position map. -/
@[expose] def strictOrder (l : List ℕ) (h : l.Perm (List.range m)) : StrictTotalOrder (Fin m) :=
  MathlibExt.GameTheory.Matching.StableMechanism.rankOrder (fun i : Fin m => l.idxOf i.val)
    (fun i _ e => Fin.ext ((List.idxOf_inj (h.mem_iff.mpr (List.mem_range.mpr i.isLt))).mp e))

/-- **The strict-order Kendall distance is the original list inversion count.** A
bounded ordered pair of alternatives and its original numeric pair determine one another.

Source: the existing `SocialChoice.kendallTau` and `Online.ListUpdate.invSet`. -/
theorem strict_distance {v l : List ℕ} (hv : v.Perm (List.range m)) (hl : l.Perm (List.range m)) :
    kendallTau (strictOrder v hv) (strictOrder l hl) = inv v l := by
  classical
  unfold kendallTau inv
  apply Finset.card_bij (fun (q : Fin m × Fin m) _ => (q.1.val,q.2.val))
  · intro q h; obtain ⟨a,b⟩ := q; have cmp := (mem_filter.mp h).2
    exact mem_invSet (contains hv a) (contains hv b) cmp.1 cmp.2
  · rintro ⟨a,b⟩ _ ⟨i,j⟩ _ e; exact Prod.ext (Fin.ext (Prod.mk.inj e).1) (Fin.ext (Prod.mk.inj e).2)
  · rintro ⟨i,j⟩ mem; obtain ⟨mi,mj,ab,ba⟩ := mem_of_mem_invSet mem
    let a : Fin m := ⟨i,List.mem_range.mp (hv.mem_iff.mp mi)⟩
    let b : Fin m := ⟨j,List.mem_range.mp (hv.mem_iff.mp mj)⟩
    exact ⟨(a,b),mem_filter.mpr ⟨by simp,ab,ba⟩,rfl⟩

private theorem idx_map (l : List (Fin m)) (a : Fin m) :
    (l.map Fin.val).idxOf a.val = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x = a
    · subst x; simp
    · have ne := fun eq => e (Fin.ext eq)
      simp [List.idxOf_cons_ne _ ne,List.idxOf_cons_ne _ e,ih]

private theorem represent (b : StrictTotalOrder (Fin m)) :
    ∃ l : List ℕ, ∃ h : l.Perm (List.range m), strictOrder l h = b := by
  obtain ⟨⟨q,nd,all⟩,rfl⟩ := exists_ballotOfRanking_eq b
  have perm : (q.map Fin.val).Perm (List.range m) := by
    apply (List.perm_ext_iff_of_nodup (nd.map Fin.val_injective) List.nodup_range).mpr
    intro i; simp only [List.mem_map,List.mem_range]; constructor
    · rintro ⟨a,_,rfl⟩; exact a.isLt
    · intro lt; exact ⟨⟨i,lt⟩,all _,rfl⟩
  refine ⟨_,perm,?_⟩; ext x y
  change (q.map Fin.val).idxOf x.val < (q.map Fin.val).idxOf y.val ↔ q.idxOf x < q.idxOf y
  rw [idx_map,idx_map]

/-- **The original voters' strict-order profile**, indexed by voter occurrences so
that repeated votes are still represented as different voters.

Source: `SocialChoice.Profile` on finite candidates and voter positions. -/
@[expose] def profile (votes : List (List ℕ)) (wf : WellFormed (m, votes, 0)) :
    Fin votes.length → StrictTotalOrder (Fin m) :=
  fun i => strictOrder (votes.get i) (wf _ (List.get_mem ..))

private theorem profile_score {votes l} (wf : WellFormed (m, votes, 0))
    (h : l.Perm (List.range m)) :
    kemenyScore (profile votes wf) (strictOrder l h) = (votes.map (fun v => inv v l)).sum := by
  unfold kemenyScore profile; simp only [strict_distance]
  rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp

/-- **The computed ranking is a Kemeny ranking of the actual strict-order profile.** Its
score in the social-choice API is the returned score, and no arbitrary strict total
order (including one not explicitly supplied by any voter) has smaller score.

Source: `SocialChoice.IsKemenyRanking`, complete-list representation of finite strict
orders, and the subset optimizer proved here. -/
theorem social_optimal {votes s l} (ret : solve m votes = some (s, l)) :
    ∃ wf : WellFormed (m,votes,0), ∃ h : l.Perm (List.range m),
      IsKemenyRanking (profile votes wf) (strictOrder l h) ∧
        kemenyScore (profile votes wf) (strictOrder l h) = s := by
  obtain ⟨present,spec⟩ := solve_spec m votes
  have wf := present.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)
  obtain ⟨perm,sc,lower⟩ := spec _ _ ret; refine ⟨wf,perm,?_,(profile_score wf perm).trans sc⟩
  intro b; obtain ⟨q,hq,rfl⟩ := represent b; rw [profile_score,profile_score,sc]; exact lower _ hq

/-- **The returned order also maximizes summed voter-pair agreements.** Ties are
permitted in this comparison of scores, though every ballot itself is a strict order.

Source: `isKemenyRanking_iff_forall_kemenyAgreement_le` applied to the computed order. -/
theorem agreement_maximal {votes s l} (ret : solve m votes = some (s, l)) :
    ∃ wf : WellFormed (m,votes,0), ∃ h : l.Perm (List.range m), ∀ b,
      kemenyAgreement (profile votes wf) b ≤
        kemenyAgreement (profile votes wf) (strictOrder l h) := by
  obtain ⟨wf,h,opt,_⟩ := social_optimal ret
  exact ⟨wf,h,(isKemenyRanking_iff_forall_kemenyAgreement_le ..).mp opt⟩

end Cslib.Algorithms.Lean.Kemeny
