/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.PairPenalty
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.MinMax

/-!
# Exact last-candidate recurrence for a directed disagreement matrix

Among arrangements of a subset `S`, try each possible last candidate `x`. Every
previous candidate goes before `x`; all incoming penalties for `x` depend only on
`S.erase x`. A least prefix can therefore replace any competing prefix without changing
this final increment. The stored witness is the actual candidate list, not just a score.
-/

public section
namespace Cslib.Algorithms.Lean.Kemeny
open Finset List.PairPenalty

/-- **A list containing exactly the members of a candidate subset, once each.**

Source: finite-set permutation representation used by the subset recurrence here. -/
@[expose] def Lists (S : Finset ℕ) (l : List ℕ) := l.Nodup ∧ l.toFinset = S

/-- **An attaining, globally minimal score and its permutation on the specified subset.**

Source: invariant of the last-candidate dynamic program here. -/
@[expose] def Best (p : ℕ → ℕ → ℕ) (S : Finset ℕ) (r : ℕ × List ℕ) :=
  Lists S r.2 ∧ total p r.2 = r.1 ∧ ∀ l, Lists S l → r.1 ≤ total p l

/-- **Append one candidate to a predecessor row.**
`extend p T x r = (r.1 + ∑ i ∈ T, p i x, r.2 ++ [x])`: the score grows by the penalties
`p i x` over the members `i` of `T`, and `x` is appended to the ranking.

Source: `List.PairPenalty.snoc_set` for permutation prefixes. -/
@[expose] def extend (p : ℕ → ℕ → ℕ) (T : Finset ℕ) (x : ℕ) (r : ℕ × List ℕ) :=
  (r.1 + ∑ i ∈ T, p i x,r.2 ++ [x])

/-- **Select a least-scoring last-candidate extension.** Stable list minimization
picks one witness when different last candidates tie.

Source: exact recurrence for oriented pair penalties proved here. -/
def choose (p : ℕ → ℕ → ℕ) (prev : Finset ℕ → ℕ × List ℕ) (S : Finset ℕ) :=
  ((S.sort.map (fun x => extend p (S.erase x) x (prev (S.erase x)))).minOn? Prod.fst).getD (0,[])

private theorem prefix_of_snoc {S : Finset ℕ} {xs : List ℕ} {x : ℕ} (ok : Lists S (xs ++ [x])) :
    x ∈ S ∧ Lists (S.erase x) xs := by
  obtain ⟨nd,eq⟩ := ok
  have h := List.nodup_append.mp nd
  have fresh : x ∉ xs := fun m => (h.2.2 x m x (by simp)) rfl
  have ins : insert x xs.toFinset = S := by simpa using eq
  refine ⟨ins ▸ mem_insert_self ..,h.1,?_⟩
  rw [← ins,erase_insert (by simpa using fresh)]

/-- **A last-candidate extension realizes the increment and is a valid ranking.** If
`x ∈ S` and `r` is a `Best` row for `S.erase x`, then the ranking of
`extend p (S.erase x) x r` lists each member of `S` once (`Lists S`), and its `total p`
equals the score `(extend p (S.erase x) x r).1`.

Source: the exact marginal cost identity for the predecessor permutation. -/
theorem extend_ok {p : ℕ → ℕ → ℕ} {S x r} (m : x ∈ S) (b : Best p (S.erase x) r) :
    Lists S (extend p (S.erase x) x r).2 ∧ total p (extend p (S.erase x) x r).2 =
      (extend p (S.erase x) x r).1 := by
  obtain ⟨⟨nd,eq⟩,sc,_⟩ := b; have fresh : x ∉ r.2 := by
    intro h; have mem : x ∈ S.erase x := eq ▸ List.mem_toFinset.mpr h; exact (notMem_erase x S) mem
  refine ⟨⟨List.nodup_append.mpr ⟨nd,by simp,by
    intro a ha b hb; obtain rfl : b = x := by simpa using hb
    exact fun eq => fresh (eq ▸ ha)⟩,?_⟩,?_⟩
  · simp [extend,eq,insert_erase m]
  · rw [extend,snoc_set p nd,eq,sc]

/-- **The subset update is optimal against every permutation of the subset.** For nonempty
`S`, if `prev (S.erase x)` is `Best` on `S.erase x` for every `x ∈ S`, then `choose p prev S`
is `Best` on `S`. The proof: any competitor on `S` has some last candidate, and replacing the
preceding order by the optimal row for the rest can only decrease total disagreement. No
assumption about the majority relation is made.

Source: last-candidate decomposition and the exact marginal penalty, proved here. -/
theorem choose_best (p : ℕ → ℕ → ℕ) {S : Finset ℕ} (ne : S.Nonempty) (prev)
    (ih : ∀ x ∈ S, Best p (S.erase x) (prev (S.erase x))) : Best p S (choose p prev S) := by
  let f := fun x => extend p (S.erase x) x (prev (S.erase x)); let ls := S.sort.map f
  have mem {x} (m : x ∈ S) : f x ∈ ls := List.mem_map_of_mem ((S.mem_sort (· ≤ ·)).mpr m)
  obtain ⟨a,ma⟩ := ne; have ht := List.ne_nil_of_mem (mem ma); let win := ls.minOn Prod.fst ht
  have picked : choose p prev S = win := by
    unfold choose; change (ls.minOn? _).getD _ = _
    rw [List.minOn?_eq_some_minOn ht]; rfl
  rw [picked]; have m : win ∈ ls := List.minOn_mem
  obtain ⟨x,inSort,chosen⟩ := List.mem_map.mp m; have hx := (S.mem_sort (· ≤ ·)).mp inSort
  have valid := extend_ok hx (ih _ hx); change f x = win at chosen
  refine ⟨chosen ▸ valid.1,chosen ▸ valid.2,?_⟩
  intro l ok; rcases l.eq_nil_or_concat' with rfl|⟨xs,y,rfl⟩
  · have empty := ok.2; simp only [List.toFinset_nil] at empty; simp [← empty] at ma
  obtain ⟨hy,pref⟩ := prefix_of_snoc ok
  have best := ih y hy; have lo := best.2.2 _ pref
  have pick : win.1 ≤ (f y).1 := List.apply_minOn_le_of_mem (f := Prod.fst) (mem hy)
  rw [snoc_set _ pref.1,pref.2]; exact pick.trans (Nat.add_le_add_right lo _)

end Cslib.Algorithms.Lean.Kemeny
