/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian.Contiguous
import Mathlib.Data.List.Infix
import Mathlib.Data.List.MinMax

/-!
# Prefix dynamic programming for weighted interval partitions

At each facility budget store a best plan for each prefix. Try every nonempty final block,
serving it at an original weighted median and taking the rest of the plan from the previous
budget. Absent cells represent infeasibility, not a zero-cost default.
-/

public section

namespace Cslib.Algorithms.Lean.LineKMedian

variable {n : ℕ}

/-- **Partition of a client list under a block budget.** The nonempty blocks in the
plan concatenate to exactly the ordered input. This predicate permits an arbitrary original
center per block; returned plans additionally put each center inside its own block.

Source: Grønlund et al., [§2.1, (2)–(3)](https://arxiv.org/pdf/1701.07204v4#page=4), for
a final interval extending a partition of a prefix. -/
@[expose] def Partition (k : ℕ) (xs : List (Fin n)) (B : Plan n) :=
  clients B = xs ∧ B.length ≤ k ∧ ∀ b ∈ B, b.2 ≠ []

private abbrev Ans (n : ℕ) := ℕ × Plan n
private abbrev Rows (n : ℕ) := List (List (Fin n) × Option (Ans n))
private def get (R : Rows n) (xs : List (Fin n)) := (R.lookup xs).join
private def add (p : Fin n → ℤ) (w : Fin n → ℕ) (t : List (Fin n))
    (a : Ans n) (j : Fin n) : Ans n :=
  (a.1 + loss p w t (p j),a.2 ++ [(j,t)])
private def choices (p : Fin n → ℤ) (w : Fin n → ℕ) (R : Rows n) (xs : List (Fin n)) :=
  (List.range xs.length).flatMap fun h =>
    (get R (xs.take h)).toList.flatMap fun a =>
      (blockMedian w (xs.drop h)).toList.map (add p w (xs.drop h) a)
private def step (p : Fin n → ℤ) (w : Fin n → ℕ) (R : Rows n) (xs : List (Fin n)) :
    Option (Ans n) :=
  if xs = [] then some (0,[]) else (choices p w R xs).minOn? Prod.fst
private def layers (p : Fin n → ℤ) (w : Fin n → ℕ) (all : List (Fin n)) : ℕ → Rows n
  | 0 => all.inits.map fun xs => (xs,if xs = [] then some (0,[]) else none)
  | k+1 => let R := layers p w all k
           all.inits.map fun xs => (xs,step p w R xs)

private lemma get_rows (keys : List (List (Fin n))) (f : List (Fin n) → Option (Ans n))
    {S} (mem : S ∈ keys) : get (keys.map (fun x => (x,f x))) S = f S := by
  induction keys with
  | nil => simp at mem
  | cons x rest ih =>
    by_cases same : S = x
    · subst S; simp [get]
    · have no := beq_eq_false_iff_ne.mpr same
      simpa [get,List.lookup,no] using ih ((List.mem_cons.mp mem).resolve_left same)

private lemma mem_choices {p : Fin n → ℤ} {w R xs z} : z ∈ choices p w R xs ↔
    ∃ h < xs.length, ∃ a, get R (xs.take h) = some a ∧
      ∃ j, blockMedian w (xs.drop h) = some j ∧ add p w (xs.drop h) a j = z := by
  simp [choices,List.mem_flatMap,List.mem_map]

private def Cell (p : Fin n → ℤ) (w : Fin n → ℕ) (k : ℕ) (xs : List (Fin n)) (q : Option (Ans n)) :=
  (∀ z, q = some z → Partition k xs z.2 ∧
      (∀ b ∈ z.2, b.1 ∈ b.2 ∧ blockMedian w b.2 = some b.1) ∧ z.1 = planCost p w z.2) ∧
    ∀ B, Partition k xs B → ∃ z, q = some z ∧ z.1 ≤ planCost p w B

private lemma empty_cell (p : Fin n → ℤ) (w : Fin n → ℕ) (k) : Cell p w k [] (some (0,[])) := by
  refine ⟨?_,fun B _ => ⟨_,rfl,Nat.zero_le _⟩⟩
  rintro z eq; obtain rfl := Option.some.inj eq; simp [Partition,clients,planCost]

private lemma step_cell {p : Fin n → ℤ} {w R k xs} (ord : xs.Pairwise (fun i j => p i ≤ p j))
    (before : ∀ h, Cell p w k (xs.take h) (get R (xs.take h))) :
    Cell p w (k+1) xs (step p w R xs) := by
  by_cases empty : xs = []
  · subst xs; simpa [step] using empty_cell p w (k+1)
  rw [step,ite_eq_right empty]; constructor
  · intro z eq; have m := List.minOn?_mem eq
    obtain ⟨h,short,a,old,j,chosen,rfl⟩ := mem_choices.mp m
    have non : xs.drop h ≠ [] := by simpa using short
    obtain ⟨j',inBlock,found,_⟩ := blockMedian_spec p w non (ord.sublist (List.drop_sublist ..))
    rw [chosen] at found; obtain rfl := Option.some.inj found
    obtain ⟨⟨cov,count,full⟩,inner,cost⟩ := (before h).1 a old
    refine ⟨⟨?_,by simp [add]; omega,?_⟩,?_,?_⟩
    · simpa [add,clients] using
        (show clients a.2 ++ xs.drop h = xs by rw [cov,List.take_append_drop])
    · intro b mb; rcases List.mem_append.mp mb with prev | last
      · exact full _ prev
      · obtain rfl := List.mem_singleton.mp last; exact non
    · intro b mb; rcases List.mem_append.mp mb with prev | last
      · exact inner _ prev
      · obtain rfl := List.mem_singleton.mp last; exact ⟨inBlock,chosen⟩
    · simp [add,planCost,cost]
  · intro B good; obtain ⟨cover,count,full⟩ := good
    obtain nil | ⟨B,e,eq⟩ := List.eq_nil_or_concat B
    · subst B; exact (empty cover.symm).elim
    rw [List.concat_eq_append] at eq; subst_vars
    let ys := clients B; let t := e.2; let h := ys.length
    have non := full e (List.mem_append_right _ (.head _))
    have endEq : clients (B ++ [e]) = ys ++ t := by simp [ys,t,clients]
    let xs := clients (B ++ [e])
    have cut1 : xs.take h = ys := by change (clients _).take _ = _; rw [endEq]; exact List.take_left
    have cut2 : xs.drop h = t := by change (clients _).drop _ = _; rw [endEq]; exact List.drop_left
    have short : h < xs.length := by dsimp only [xs]; rw [endEq,List.length_append]
                                     have := List.length_pos_iff.mpr non; dsimp [h,t]; omega
    have prev : Partition k (xs.take h) B := by
      refine ⟨cut1.symm,?_,fun b m => full _ (List.mem_append_left _ m)⟩
      simp only [List.length_append,List.length_singleton] at count; omega
    obtain ⟨a,old,better⟩ := (before h).2 B prev
    have sorted := ord.sublist (List.drop_sublist h xs); rw [cut2] at sorted
    obtain ⟨j,_,picked,cheaper⟩ := blockMedian_spec p w non sorted
    let z := add p w t a j
    have mem : z ∈ choices p w R xs := mem_choices.mpr ⟨h,short,a,old,j,cut2 ▸ picked,by rw [cut2]⟩
    have ne := List.ne_nil_of_mem mem
    refine ⟨_,List.minOn?_eq_some_minOn ne,
      (List.apply_minOn_le_of_mem (f := Prod.fst) mem).trans ?_⟩
    have b := cheaper (p e.1); simpa [z,add,t,planCost] using Nat.add_le_add better b

/-- **Weighted interval dynamic program on a supplied client list.** Try every final block
and retain a minimum-cost candidate for each prefix and budget. When the given coordinates
are nondecreasing, the chosen block medians attain the true minimum. Unlike `solve`, this
routine does not check or sort its input and can return a suboptimal cost on an unsorted list.

Source: Grønlund et al., [§2.1, (2)–(3)](https://arxiv.org/pdf/1701.07204v4#page=4) and
[§4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for the prefix recurrence and its median
specialization. The weighted version and at-most budget are proved here. -/
def partition (p : Fin n → ℤ) (w : Fin n → ℕ) (xs : List (Fin n)) (k : ℕ) : Option (ℕ × Plan n) :=
  get (layers p w xs k) xs

private theorem layers_ok (p : Fin n → ℤ) (w : Fin n → ℕ) (all : List (Fin n))
    (sorted : all.Pairwise (fun i j => p i ≤ p j)) (k) {xs} (pre : xs <+: all) :
    Cell p w k xs (get (layers p w all k) xs) := by
  induction k generalizing xs with
  | zero =>
    rw [layers,get_rows _ _ ((List.mem_inits ..).mpr pre)]; split
    next empty => subst xs; exact empty_cell ..
    next non =>
      refine ⟨fun _ eq => by contradiction,?_⟩; intro B h
      have zero : B = [] := List.length_eq_zero_iff.mp (by have := h.2.1; omega)
      subst B; exact (non h.1.symm).elim
  | succ k ih =>
    rw [layers,get_rows _ _ ((List.mem_inits ..).mpr pre)]
    exact step_cell (sorted.sublist pre.sublist) fun j => ih ((List.take_prefix j xs).trans pre)

/-- **Optimality on a client list in nondecreasing coordinate order.** For such a list the
reported cost is attained and every returned block uses an original weighted median. No other
partition within budget is cheaper, even if its centers are not in their own blocks.

Source: Grønlund et al., [§§2.1, 4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for the
prefix decomposition; weighted optimality and the site-index witness are proved here. -/
theorem partition_spec (p : Fin n → ℤ) (w : Fin n → ℕ) (xs : List (Fin n))
    (sorted : xs.Pairwise (fun i j => p i ≤ p j)) (k : ℕ) :
    (∀ z, partition p w xs k = some z → Partition k xs z.2 ∧
      (∀ b ∈ z.2, b.1 ∈ b.2 ∧ blockMedian w b.2 = some b.1) ∧
      z.1 = planCost p w z.2) ∧
    ∀ B, Partition k xs B → ∃ z, partition p w xs k = some z ∧ z.1 ≤ planCost p w B :=
  layers_ok p w xs sorted k (List.prefix_refl _)

end Cslib.Algorithms.Lean.LineKMedian
