/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexRankingDefs
public import Mathlib.Data.Finset.Card
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max

/-!
# Vertex rankings on a subset of a finite graph

A ranking separates equal-colored distinct vertices on every simple path by a larger color.
Inside a connected subproblem the highest used color occurs once. Across disconnected parts,
the same palette may be used independently. We compute one component by growing along edges
inside the current subset, never through a deleted vertex.
-/

public section

namespace Cslib.Algorithms.Lean.ExactVertexRanking

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- **Vertex ranking inside a subset.** Every simple path that stays inside the set and
joins two distinct, equally ranked vertices meets a vertex ranked strictly higher.

Source: Karpas, Neiman and Smorodinsky, [§1, p. 1](https://arxiv.org/pdf/1609.06111v1#page=1),
for the all-simple-paths definition, restricted here to paths within a vertex set. -/
@[expose] def RanksOn (S : Finset (Fin n)) (c : Fin n → ℕ) : Prop :=
  ∀ ⦃x y⦄ (p : G.Walk x y), p.IsPath → (∀ v ∈ p.support, v ∈ S) → x ≠ y → c x = c y →
    ∃ v ∈ p.support, c x < c v

/-- **Restriction to a smaller vertex set.** A ranking of a set remains valid when
vertices are removed, without changing the ranks on the remaining vertices.

Source: immediate from the path definition in Karpas et al.,
[§1](https://arxiv.org/pdf/1609.06111v1#page=1). -/
theorem RanksOn.restrict {S T : Finset (Fin n)} {c} (ok : RanksOn G S c) (sub : T ⊆ S) :
    RanksOn G T c := by
  intro x y p hp mem; exact ok p hp (fun v m => sub (mem v m))

private def stay (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ∈ S ∧ y ∈ S ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.2.2⟩

private theorem closed_walk {H : SimpleGraph (Fin n)} {P : Fin n → Prop}
    (step : ∀ x y, H.Adj x y → P x → P y) {x y} (p : H.Walk x y) (hx : P x) :
    ∀ v ∈ p.support, P v := by
  induction p with
  | nil => simpa using hx
  | @cons u v z h q ih =>
    intro w hw; rcases List.mem_cons.mp hw with rfl | m
    · exact hx
    · exact ih (step _ _ h hx) _ m

/-- **Connected inside the subproblem.** Every two vertices of the given set can be
joined by a simple path whose vertices all lie in that set. The empty set satisfies
this pairwise property vacuously.

Source: Karpas et al., [§1.1, p. 2](https://arxiv.org/pdf/1609.06111v1#page=2), for the
path-family viewpoint. The connected-subproblem criterion is proved here. -/
@[expose] def Joined (S : Finset (Fin n)) : Prop := ∀ x ∈ S, ∀ y ∈ S,
  ∃ p : G.Walk x y, p.IsPath ∧ ∀ v ∈ p.support, v ∈ S

private theorem path_inside {S : Finset (Fin n)} {x y} (hx : x ∈ S) (h : (stay G S).Reachable x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ v ∈ p.support, v ∈ S := by
  obtain ⟨q,hq⟩ := h.exists_isPath
  have sub : stay G S ≤ G := fun _ _ a => a.2.2
  refine ⟨q.mapLe sub,hq.mapLe sub,?_⟩; rw [SimpleGraph.Walk.support_mapLe_eq_support]
  exact closed_walk (H := stay G S) (P := (· ∈ S)) (fun _ _ a _ => a.2.1) q hx

/-- **There is a unique highest-ranked vertex on a nonempty connected set.** Given
any valid ranking, removing this vertex leaves a ranking using strictly smaller values
than its color on the entire remainder.

Source: the path definition in Karpas et al., [§1](https://arxiv.org/pdf/1609.06111v1#page=1).
The extremal-vertex consequence on connected induced subsets is proved here. -/
theorem highest {S : Finset (Fin n)} {c : Fin n → ℕ} (ok : RanksOn G S c) (conn : Joined G S)
    (ne : S.Nonempty) : ∃ r ∈ S, ∀ x ∈ S.erase r, c x < c r := by
  classical
  obtain ⟨r,hr,maximal⟩ := S.exists_max_image c ne
  refine ⟨r,hr,?_⟩; intro x hx
  obtain ⟨diff,mem⟩ := mem_erase.mp hx
  refine lt_of_le_of_ne (maximal x mem) (fun eq => ?_)
  obtain ⟨p,path,ins⟩ := conn x mem r hr
  obtain ⟨z,m,h⟩ := ok p path ins diff eq
  exact h.not_ge ((maximal z (ins z m)).trans_eq eq.symm)

/-- **Adding one new highest rank.** A ranking of the graph after deleting a vertex,
with all its remaining ranks below $h$, extends by assigning rank $h$ to that vertex.

Source: deduced here from Karpas et al., [§1](https://arxiv.org/pdf/1609.06111v1#page=1). -/
theorem raise_root {S : Finset (Fin n)} (r : Fin n) {c : Fin n → ℕ} {h : ℕ}
    (ok : RanksOn G (S.erase r) c) (small : ∀ x ∈ S.erase r, c x < h) :
    RanksOn G S (Function.update c r h) := by
  intro x y p hp inside ne same
  have cx := inside x p.start_mem_support; have cy := inside y p.end_mem_support
  by_cases xr : x = r
  · subst x; have yr := Ne.symm ne; have bound := small y (mem_erase.mpr ⟨yr,cy⟩)
    simp only [Function.update_self,Function.update_of_ne yr] at same; omega
  · by_cases yr : y = r
    · subst y; have bound := small x (mem_erase.mpr ⟨xr,cx⟩)
      simp only [Function.update_self,Function.update_of_ne xr] at same; omega
    · have v := small x (mem_erase.mpr ⟨xr,cx⟩)
      simp only [Function.update_of_ne xr,Function.update_of_ne yr] at same
      by_cases hit : r ∈ p.support
      · exact ⟨r,hit,by simpa [Function.update_of_ne xr] using v⟩
      · have ins (z) (m : z ∈ p.support) : z ∈ S.erase r :=
          mem_erase.mpr ⟨fun eq => hit (eq ▸ m),inside z m⟩
        obtain ⟨z,m,more⟩ := ok p hp ins ne same
        have zr := (mem_erase.mp (ins z m)).1
        exact ⟨z,m,by simpa [Function.update_of_ne xr,Function.update_of_ne zr] using more⟩

/-- **Combining disjoint components reuses the palette.** If no edge within the
subproblem crosses from a part to its complement, rankings of both parts can be
combined without increasing the larger palette size.

Source: deduced here from Karpas et al., [§1](https://arxiv.org/pdf/1609.06111v1#page=1),
by keeping each path on its own side. -/
theorem combine_parts {S C : Finset (Fin n)} {l r : Fin n → ℕ}
    (closed : ∀ x ∈ C, ∀ y ∈ S, G.Adj x y → y ∈ C) (hl : RanksOn G C l)
    (hr : RanksOn G (S \ C) r) : RanksOn G S (fun x => if x ∈ C then l x else r x) := by
  intro x y p hp ins ne eq
  have side (z) (m : z ∈ p.support) : z ∈ C ↔ x ∈ C := by
    have propagate {u v} (adj : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S) : u ∈ C ↔ v ∈ C :=
      ⟨fun h => closed _ h _ hv adj,fun h => closed _ h _ hu adj.symm⟩
    have gen {i j} (q : G.Walk i j) (inside : ∀ v ∈ q.support, v ∈ S) :
        ∀ v ∈ q.support, v ∈ C ↔ i ∈ C := by
      induction q with
      | nil => simp
      | @cons i j k adj tail ih =>
        intro v h; rcases List.mem_cons.mp h with rfl | m
        · rfl
        · exact (ih (fun v hv => inside v (List.mem_cons_of_mem _ hv)) _ m).trans
            (propagate adj (inside _ (by simp)) (inside _ (by simp))).symm
    exact gen p ins z m
  by_cases left : x ∈ C
  · have all (z) (m : z ∈ p.support) := (side z m).mpr left
    obtain ⟨z,m,lt⟩ := hl p hp all ne (by simpa [left,all y p.end_mem_support] using eq)
    exact ⟨z,m,by simpa [left,all z m] using lt⟩
  · have all (z) (m : z ∈ p.support) : z ∉ C := fun h => left ((side z m).mp h)
    obtain ⟨z,m,lt⟩ := hr p hp (fun z m => mem_sdiff.mpr ⟨ins z m,all z m⟩) ne
      (by simpa [left,all y p.end_mem_support] using eq)
    exact ⟨z,m,by simpa [left,all z m] using lt⟩

variable [DecidableRel G.Adj]

-- At most n expansions are needed, regardless of ties in the next choice.
private def grow (S : Finset (Fin n)) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0,C => C
  | k+1,C =>
    let fringe := S.filter fun y => y ∉ C ∧ ∃ x ∈ C, G.Adj x y
    if h : fringe.Nonempty then grow S k (insert (fringe.min' h) C) else C

/-- **One component inside a vertex subset.** When the seed belongs to the subset, grow
its component by adding adjacent unreached members of the subset. The seed itself
is not checked: if it lies outside the subset it is still retained, and can connect
vertices that are disconnected in the induced graph.

Source: the component split in this vertex-ranking algorithm is proved here. See Karpas et al.,
[§1](https://arxiv.org/pdf/1609.06111v1#page=1), for the objective. -/
def component (S : Finset (Fin n)) (s : Fin n) := grow G S n {s}

/-- **Component certificate.** Starting inside the subset gives a nonempty connected
part containing the seed. It lies inside the subset and is closed under adjacency to
any other vertex of the subset.

Source: proved here for the ranking recurrence; Karpas et al.,
[§1](https://arxiv.org/pdf/1609.06111v1#page=1), define the ranking objective. -/
theorem component_spec (S : Finset (Fin n)) (s : Fin n) (hs : s ∈ S) :
    let C := component G S s
    s ∈ C ∧ C ⊆ S ∧ Joined G C ∧ ∀ x ∈ C, ∀ y ∈ S, G.Adj x y → y ∈ C := by
  let R := stay G S
  have walk (k : ℕ) (C : Finset (Fin n)) (seed : s ∈ C) (sub : C ⊆ S)
      (reach : ∀ v ∈ C, R.Reachable s v) (room : S.card - C.card ≤ k) :
      let D := grow G S k C
      s ∈ D ∧ D ⊆ S ∧ (∀ v ∈ D, R.Reachable s v) ∧ ∀ x ∈ D, ∀ y ∈ S, G.Adj x y → y ∈ D := by
    induction k generalizing C with
    | zero =>
      have eq : C = S := eq_of_subset_of_card_le sub (by omega)
      subst C; exact ⟨seed,Subset.rfl,reach,fun _ _ _ h _ => h⟩
    | succ k ih =>
      let fringe := S.filter fun y => y ∉ C ∧ ∃ x ∈ C, G.Adj x y
      by_cases h : fringe.Nonempty
      · rw [grow,dite_eq_left h]
        have m := mem_filter.mp (min'_mem fringe h)
        obtain ⟨sy,nc,x,hx,adj⟩ := m
        refine ih _ (mem_insert_of_mem seed) (insert_subset sy sub) ?_ ?_
        · intro v mem; rcases mem_insert.mp mem with rfl | old
          · exact (reach _ hx).trans (show R.Adj x _ from ⟨sub hx,sy,adj⟩).reachable
          · exact reach _ old
        · rw [card_insert_of_notMem nc]; omega
      · rw [grow,dite_eq_right h]
        refine ⟨seed,sub,reach,?_⟩; intro x hx y hy adj; by_contra out
        exact h ⟨y,mem_filter.mpr ⟨hy,out,x,hx,adj⟩⟩
  have card := card_le_univ S; rw [Fintype.card_fin] at card
  obtain ⟨mem,sub,reach,closed⟩ := walk n {s} (by simp) (singleton_subset_iff.mpr hs)
    (by intro v h; obtain rfl := mem_singleton.mp h; exact Reachable.rfl) (by omega)
  refine ⟨mem,sub,?_,closed⟩; intro x hx y hy
  obtain ⟨p,hp,ins⟩ := path_inside G (sub hx) ((reach _ hx).symm.trans (reach _ hy))
  refine ⟨p,hp,?_⟩
  have aux {x y} (q : G.Walk x y) (inside : ∀ z ∈ q.support, z ∈ S)
      (start : x ∈ component G S s) : ∀ z ∈ q.support, z ∈ component G S s := by
    induction q with
    | nil => simpa using start
    | cons a t ih =>
      intro z hz; rcases List.mem_cons.mp hz with rfl | m
      · exact start
      · exact ih (fun _ h => inside _ (List.mem_cons_of_mem _ h))
          (closed _ start _ (inside _ (by simp)) a) _ m
  exact aux p ins hx

end Cslib.Algorithms.Lean.ExactVertexRanking
