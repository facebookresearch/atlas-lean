/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Prefix
public import Mathlib.Data.List.Sublists

/-!
# Materialized prefix matching for one target tiling

Each subset row either fails or retains one ordering of those particular target blocks
that reads a source prefix. The final piece is tried at each possible original target
ID, reading the preceding row with that ID removed. Prefix agreement makes the choice
of predecessor representative immaterial.
-/

public section
namespace Cslib.Algorithms.Lean.CommonPartition
open Finset

/-- **Exact presence and soundness for a prefix-table record.** `Exact A Q S o` holds when `o` is
`some` exactly when some `l` satisfies `Fits A Q S l`, and every `l` with `o = some l` satisfies it.

Source: defined here (source-prefix and disjoint-occurrence invariant). -/
@[expose] def Exact (A : List ℕ) (Q : List (List ℕ)) (S : Finset ℕ) (o : Option (List ℕ)) :=
  (o.isSome ↔ ∃ l, Fits A Q S l) ∧ ∀ l, o = some l → Fits A Q S l

private def attempt (A : List ℕ) (Q : List (List ℕ)) (S : Finset ℕ)
    (prev : Finset ℕ → Option (List ℕ)) (x : ℕ) := do
  let l ← prev (S.erase x)
  if (pieces Q l).flatten ++ Q.getD x [] <+: A then some (l++[x]) else none

-- This works on original block IDs, not on a finite set of distinct block values.
/-- **Try appending one unused target block and keep the first successful occurrence order.**
`update A Q S prev` tries the elements `x` of `S` in increasing order; when
`prev (S.erase x) = some l` and the blocks of `l` followed by block `x` form a prefix of `A`, the
candidate is `l ++ [x]`. It returns the first candidate, or `none`.

Source: defined here (last-block recurrence on the matched source prefix). -/
def update (A : List ℕ) (Q : List (List ℕ)) (S : Finset ℕ) (prev) :=
  (S.sort.filterMap (attempt A Q S prev)).head?

-- In the completeness direction a witness can have a different preceding occurrence order from the
-- table row; both read the same prefix, so the same last block still fits.
/-- **A single nonempty-subset update is exact.** If `S` is nonempty and `prev (S.erase x)` is an
exact record for `S.erase x` for every `x ∈ S`, then `update A Q S prev` is an exact record for `S`.

Source: `prefix_agree` and the last-block decomposition proved here. -/
theorem update_exact (A : List ℕ) (Q : List (List ℕ)) (S : Finset ℕ) (ne : S.Nonempty) (prev)
    (ih : ∀ x ∈ S, Exact A Q (S.erase x) (prev (S.erase x))) : Exact A Q S (update A Q S prev) := by
  let ls := S.sort.filterMap (attempt A Q S prev)
  have sound {l} (m : l ∈ ls) : Fits A Q S l := by
    obtain ⟨i,mi,ret⟩ := List.mem_filterMap.mp m; have mx := (S.mem_sort (· ≤ ·)).mp mi
    cases eq : prev (S.erase i) with
    | none => simp [attempt,eq] at ret
    | some q =>
      by_cases hit : (pieces Q q).flatten ++ Q.getD i [] <+: A
      · have e : q++[i] = l := by simpa [attempt,eq,-List.getD_eq_getElem?_getD,hit] using ret
        exact e ▸ fits_snoc mx ((ih _ mx).2 _ eq) hit
      · simp [attempt,eq,-List.getD_eq_getElem?_getD,hit] at ret
  have complete {l} (ok : Fits A Q S l) : ∃ u, u ∈ ls := by
    rcases l.eq_nil_or_concat' with rfl|⟨q,i,rfl⟩
    · have e := ok.2.1; exact (ne.ne_empty e.symm).elim
    obtain ⟨mx,sm,hit⟩ := peel ok
    obtain ⟨w,eq⟩ := Option.isSome_iff_exists.mp ((ih _ mx).1.mpr ⟨q,sm⟩)
    have h := (ih _ mx).2 _ eq; rw [← prefix_agree h sm] at hit
    exact ⟨w++[i],List.mem_filterMap.mpr ⟨i,(S.mem_sort (· ≤ ·)).mpr mx,
      by simp [attempt,eq,-List.getD_eq_getElem?_getD,hit]⟩⟩
  change (ls.head?.isSome ↔ _) ∧ ∀ l, ls.head? = some l → _
  cases e : ls with
  | nil =>
    have no : ¬∃ l, Fits A Q S l := by rintro ⟨l,ok⟩; obtain ⟨_,m⟩ := complete ok; simp [e] at m
    simp [no]
  | cons a l =>
    have ok := sound (show a ∈ ls from e ▸ List.mem_cons_self ..)
    exact ⟨⟨fun _ => ⟨a,ok⟩,fun _ => rfl⟩,fun _ h => Option.some.inj h ▸ ok⟩

-- Only one order is retained per subset; the solver never tries all permutations of a particular
-- tiling.
/-- **Group the target-block subsets by cardinality.** `keys U k` lists the sets of entries of the
length-`k` sublists of `U.sort`, in the order that `List.sublistsLen` gives.

Source: `List.sublistsLen` of the sorted original target-block indices. -/
@[expose] def keys (U : Finset ℕ) (k : ℕ) := (U.sort.sublistsLen k).map List.toFinset

-- This counts records, not the time of list lookup or of checking a matching substring.
/-- **The number of rows in a cardinality layer is binomial.** `keys U k` has `U.card.choose k`
entries.

Source: Mathlib `List.length_sublistsLen`. -/
theorem keys_length (U : Finset ℕ) (k) : (keys U k).length = U.card.choose k := by
  simp [keys,List.length_sublistsLen]

private theorem has_key {S U : Finset ℕ} (sub : S ⊆ U) : S ∈ keys U S.card := by
  let l := U.sort.filter (fun i => i ∈ S)
  have same : l.toFinset = S := by
    ext i; simp only [l,List.mem_toFinset,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  have nd : l.Nodup := (U.sort_nodup (· ≤ ·)).filter _
  have len : l.length = S.card := by rw [← same,List.toFinset_card_of_nodup nd]
  exact List.mem_map.mpr ⟨l,List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩,same⟩

-- The preceding layer is evaluated once before its rows are read by any extension.
/-- **Compute the subset layer for a single destination tiling.** `layer A Q U 0 = [(∅, some [])]`,
and `layer A Q U (k + 1)` pairs each `S` in `keys U (k + 1)` with `update A Q S prev`, where
`prev T` is the entry for `T` in `layer A Q U k`, or `none`.

Source: defined here (cardinality tabulation of the proved prefix recurrence). -/
def layer (A : List ℕ) (Q : List (List ℕ)) (U : Finset ℕ) : ℕ → List (Finset ℕ × Option (List ℕ))
  | 0 => [(∅,some [])]
  | k+1 => let prev := layer A Q U k
           (keys U (k+1)).map (fun S => (S,update A Q S (fun T => (prev.lookup T).getD none)))

private theorem lookup_key (ks : List (Finset ℕ)) (f : Finset ℕ → Option (List ℕ))
    {S} (m : S ∈ ks) :
    ((ks.map (fun T => (T,f T))).lookup S).getD none = f S := by
  induction ks with
  | nil => cases m
  | cons T ts ih =>
    by_cases e : T = S
    · subst T; simp
    · have neq := beq_eq_false_iff_ne.mpr (Ne.symm e)
      simpa [List.lookup_cons,neq] using ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))

/-- **Every genuine in-layer lookup gives the exact prefix-placement answer.** For `S ⊆ U` with `k`
elements, the entry for `S` in `layer A Q U k` (or `none`) is an exact record for `S`.

Source: derived here (induction over original target-block subset lookups). -/
theorem layer_exact (A : List ℕ) (Q : List (List ℕ)) (U : Finset ℕ) (k S) (sub : S ⊆ U)
    (sz : S.card = k) : Exact A Q S (((layer A Q U k).lookup S).getD none) := by
  induction k generalizing S with
  | zero =>
    obtain rfl := card_eq_zero.mp sz; have ok : Fits A Q ∅ [] := ⟨.nil,rfl,List.nil_prefix⟩
    simp only [layer,List.lookup_cons,beq_self_eq_true,Option.getD_some]
    exact ⟨⟨fun _ => ⟨[],ok⟩,fun _ => rfl⟩,fun _ eq => Option.some.inj eq ▸ ok⟩
  | succ k ih =>
    have m := has_key sub; rw [sz] at m; rw [layer,lookup_key _ _ m]
    apply update_exact _ _ _ (card_pos.mp (by omega)); intro x mx
    apply ih _ ((erase_subset ..).trans sub); rw [card_erase_of_mem mx]; omega

end Cslib.Algorithms.Lean.CommonPartition
