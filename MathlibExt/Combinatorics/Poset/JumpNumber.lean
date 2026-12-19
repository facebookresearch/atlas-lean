/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Poset.LinearExtensionHassePath
public import Mathlib.Order.Antichain
import Mathlib.Data.List.Induction

/-!
# Jumps and consecutive increasing chains in a linear extension

A jump is an adjacent incomparable pair, not an arbitrary incomparable pair in the order.
Cut an extension exactly at its jumps to obtain consecutive increasing runs. No splitting
of that same list into increasing chains can use fewer blocks.
-/

public section

namespace FinPoset.JumpNumber

variable {P : Type*} [PartialOrder P] [DecidableLE P]

/-- **Penalty for an adjacent pair.** The cost is one for two incomparable elements of the
original poset and zero for comparable elements. This is symmetric, although a linear
extension can traverse a comparable pair only in the increasing direction.

Source: Cavalcante, Urrutia and dos Santos, [§1, p. 3](https://arxiv.org/pdf/2209.01270v1#page=3),
for the classical (linear) jump number. -/
@[expose] def penalty (a b : P) : ℕ := if a ≤ b ∨ b ≤ a then 0 else 1

/-- **Number of jumps in a list.** Sum the penalties on consecutive positions. The
empty list and a singleton have no jumps.

Source: Cavalcante et al., [§1, p. 3](https://arxiv.org/pdf/2209.01270v1#page=3), for
consecutive incomparable pairs in a linear extension. -/
@[expose] def jumps : List P → ℕ
  | [] | [_] => 0
  | x::y::xs => penalty x y + jumps (y::xs)

/-- **Jumps after appending one element.** The added cost depends on the previous
last element, not just the set of completed elements. There is no charge when starting.

Source: immediate from the linear jump definition of Cavalcante et al.,
[§1](https://arxiv.org/pdf/2209.01270v1#page=3); the recurrence is proved here. -/
theorem jumps_snoc (l : List P) (b : P) :
    jumps (l ++ [b]) = jumps l + (l.getLast?.map (fun a => penalty a b)).getD 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases xs with
    | nil => simp [jumps]
    | cons y ys => change penalty x y + jumps ((y::ys) ++ [b]) = _
                   rw [ih]; simp [jumps,Nat.add_assoc]

-- The head block always contains its starting element, even for a singleton.
private def cut (x : P) : List P → List P × List (List P)
  | [] => ([x],[])
  | y::ys =>
    let (b,bs) := cut y ys
    if penalty x y = 1 then ([x],b::bs) else (x::b,bs)

/-- **Split a list at adjacent incomparable pairs.** Keep its order and make no empty blocks.
For a linear extension each block is a strictly increasing chain. For an arbitrary list,
only consecutive elements of each block need be comparable. The empty list gives no blocks.

Source: derived here from the classical jump definition in Cavalcante et al.,
[§1](https://arxiv.org/pdf/2209.01270v1#page=3). -/
def runs : List P → List (List P)
  | [] => []
  | x::xs => let (b,bs) := cut x xs; b::bs

private theorem cut_spec (x : P) (xs : List P) :
    let q := cut x xs
    q.1.head? = some x ∧ q.1 ++ q.2.flatten = x::xs ∧ q.2.length = jumps (x::xs) ∧
      ∀ b ∈ q.1::q.2, b ≠ [] ∧ b.IsChain (fun a b => penalty a b = 0) := by
  induction xs generalizing x with
  | nil => simp [cut,jumps]
  | cons y ys ih =>
    generalize eq : cut y ys = q
    obtain ⟨b,bs⟩ := q
    have h := ih y; rw [eq] at h
    obtain ⟨head,cover,size,good⟩ := h
    have notnil : b ≠ [] := (good b (.head _)).1
    obtain ⟨z,zs,rfl⟩ := List.exists_cons_of_ne_nil notnil
    simp only [List.head?_cons,Option.some.injEq] at head; subst z
    have chain := (good (y::zs) (.head _)).2
    change bs.length = jumps (y::ys) at size
    by_cases jump : penalty x y = 1
    · simp only [cut,eq,ite_eq_left jump]
      refine ⟨rfl,by simpa using cover,by simp [jumps,jump,size,Nat.add_comm],?_⟩
      intro d m; rcases List.mem_cons.mp m with rfl | m
      · simp
      · exact good _ m
    · simp only [cut,eq,ite_eq_right jump]
      have zero : penalty x y = 0 := by unfold penalty at jump ⊢; split <;> simp_all
      refine ⟨rfl,by simpa using cover,by simp [jumps,zero,size],?_⟩
      intro d m; rcases List.mem_cons.mp m with rfl | m
      · exact ⟨by simp,List.isChain_cons_cons.mpr ⟨zero,chain⟩⟩
      · exact good d (.tail _ m)

/-- **Run count and reconstruction.** Flattening the nonempty runs gives the input.
For nonempty input their number is one more than its number of jumps; consecutive elements
inside each run are comparable in the original order.

Source: proved here from the jump definition in Cavalcante et al.,
[§1, p. 3](https://arxiv.org/pdf/2209.01270v1#page=3). -/
theorem runs_spec (l : List P) : (runs l).flatten = l ∧
    (runs l).length = jumps l + (if l = [] then 0 else 1) ∧
    ∀ b ∈ runs l, b ≠ [] ∧ b.IsChain (fun a b => penalty a b = 0) := by
  cases l with
  | nil => simp [runs,jumps]
  | cons x xs =>
    obtain ⟨_,cover,count,good⟩ := cut_spec x xs
    exact ⟨cover,by simp [runs,count,Nat.add_comm],good⟩

omit [PartialOrder P] [DecidableLE P] in
private theorem block_sublist {b : List P} {bs : List (List P)} (m : b ∈ bs) :
    b.Sublist bs.flatten := by
  induction bs with
  | nil => simp at m
  | cons t ts ih => rcases List.mem_cons.mp m with rfl | old
                    · exact List.sublist_append_left ..
                    · exact (ih old).trans (List.sublist_append_right ..)

/-- **Runs of a linear extension are strictly increasing chains.** No incomparable pair
occurs inside an entire run: transitivity upgrades adjacent increases to all pairs.

Source: derived here for the classical linear jump problem of Cavalcante et al.,
[§1](https://arxiv.org/pdf/2209.01270v1#page=3). -/
theorem runs_increasing {l : List P} (h : l ∈ linearExtensionLists P) {b} (m : b ∈ runs l) :
    b.Pairwise (· < ·) := by
  have spec := runs_spec l
  have sub := block_sublist m; rw [spec.1] at sub
  have nd := sub.nodup h.1
  have order := h.2.2.sublist sub
  have increasing (b : List P) (order : b.Pairwise fun a b => ¬ b < a) (nd : b.Nodup)
      (chain : b.IsChain fun a b => penalty a b = 0) : b.IsChain (· < ·) := by
    induction b with
    | nil => simp
    | cons x xs ih => cases xs with
      | nil => simp
      | cons y ys =>
        obtain ⟨cmp,rest⟩ := List.isChain_cons_cons.mp chain
        obtain ⟨back,tail⟩ := List.pairwise_cons.mp order
        have neq : x ≠ y := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ .head _)
        apply List.isChain_cons_cons.mpr; refine ⟨?_,ih tail (List.nodup_cons.mp nd).2 rest⟩
        by_cases xy : x ≤ y
        · exact lt_of_le_of_ne xy neq
        · have yx : y ≤ x := by simpa [penalty,xy] using cmp
          exact (back y (.head _) (lt_of_le_of_ne yx (Ne.symm neq))).elim
  exact (increasing b order nd (spec.2.2 b m).2).pairwise

private theorem append_le (l r : List P) : jumps (l ++ r) ≤ jumps l + jumps r + 1 := by
  induction l with
  | nil => simp [jumps]
  | cons x l ih => cases l with
    | nil => cases r with
      | nil => simp [jumps]
      | cons y ys => change penalty x y + jumps (y::ys) ≤ 0 + jumps (y::ys) + 1
                     unfold penalty; split <;> omega
    | cons y ys =>
      change penalty x y + jumps ((y::ys) ++ r) ≤ penalty x y + jumps (y::ys) + jumps r + 1
      omega

private theorem chain_zero (l : List P) (h : l.Pairwise (· < ·)) : jumps l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => cases l with
    | nil => rfl
    | cons y ys =>
      have a := (List.pairwise_cons.mp h).1 y (.head _)
      simp [jumps,penalty,a.le,ih (List.pairwise_cons.mp h).2]

/-- **Any partition into consecutive increasing chains bounds the number of jumps.**
With $s$ blocks the flattened order has at most $s-1$ jumps, truncated at zero. In
particular, together with the run-count identity, splitting at jumps is optimal for a
nonempty linear extension. This need not equal the size of an unrestricted chain cover.

Source: derived here from the adjacent-pair definition of Cavalcante et al.,
[§1](https://arxiv.org/pdf/2209.01270v1#page=3). -/
theorem jumps_flatten_le (B : List (List P)) (h : ∀ b ∈ B, b.Pairwise (· < ·)) :
    jumps B.flatten ≤ B.length - 1 := by
  induction B with
  | nil => simp [jumps]
  | cons b B ih =>
    have zero := chain_zero b (h _ (.head _)); cases B with
    | nil => simp [zero]
    | cons c cs =>
      have rest := ih (fun t m => h t (.tail _ m)); have total := append_le b (c::cs).flatten
      rw [zero,Nat.zero_add] at total
      change jumps (b ++ (c::cs).flatten) ≤ (b::c::cs).length - 1
      simp only [List.length_cons] at rest ⊢; omega

/-- **Antichains lower-bound jumps.** In any linear extension, a finite antichain has
at most one member in each increasing run. Thus its size is at most the jump count plus
one (and is zero for the empty extension). The bound need not be attained.

Source: derived here from the jump definition of Cavalcante et al.,
[§1](https://arxiv.org/pdf/2209.01270v1#page=3), using consecutive chain runs. -/
theorem antichain_bound {l : List P} (extn : l ∈ linearExtensionLists P) (A : Finset P)
    (anti : IsAntichain (· ≤ ·) (A : Set P)) : A.card ≤ jumps l + (if l = [] then 0 else 1) := by
  classical
  let select := fun x : P => decide (x ∈ A)
  have per {b} (m : b ∈ runs l) : (b.filter select).length ≤ 1 := by
    have ch := (runs_increasing extn m).sublist (List.filter_sublist (p := select) (l := b))
    have inside {x} (hx : x ∈ b.filter select) : x ∈ A :=
      of_decide_eq_true (List.mem_filter.mp hx).2
    generalize eq : b.filter select = s at ch inside ⊢
    cases s with
    | nil => simp
    | cons x xs => cases xs with
      | nil => simp
      | cons y ys =>
        have lt := (List.pairwise_cons.mp ch).1 y (.head _)
        exact (anti.not_lt (inside (.head _)) (inside (.tail _ (.head _))) lt).elim
  have all (B : List (List P)) (sub : B ⊆ runs l) :
      (B.flatten.filter select).length ≤ B.length := by
    induction B with
    | nil => simp
    | cons b B ih =>
      have small := per (sub (.head _)); have rest := ih (fun _ h => sub (.tail _ h))
      simp only [List.flatten_cons,List.filter_append,List.length_append,List.length_cons]; omega
  have size := all (runs l) (fun _ h => h); rw [(runs_spec l).1,(runs_spec l).2.1] at size
  have key : (l.filter select).toFinset = A := by ext x; simp [select,extn.2.1 x]
  exact (key ▸ List.toFinset_card_le _).trans size

/-- **Comparable consecutive elements of an extension form a cover.** A non-jump step
in a linear extension cannot pass over any intermediate element of the original poset:
that element would have to occur strictly between the two neighboring positions.

Source: Cavalcante et al., [§§1–1.1, pp. 3–4](https://arxiv.org/pdf/2209.01270v1#page=4),
for jumps and covers. The adjacency implication is proved here. -/
theorem cover_of_no_jump {left right : List P} {x y : P}
    (h : left ++ x::y::right ∈ linearExtensionLists P) (zero : penalty x y = 0) : x ⋖ y := by
  obtain ⟨_,tail,between⟩ := List.pairwise_append.mp h.2.2
  obtain ⟨before,rest⟩ := List.pairwise_cons.mp tail
  have nd := (List.nodup_append.mp h.1).2.1
  have ne : x ≠ y := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ .head _)
  have lt : x < y := by
    by_cases xy : x ≤ y
    · exact lt_of_le_of_ne xy ne
    · have yx : y ≤ x := by simpa [penalty,xy] using zero
      exact (before y (.head _) (lt_of_le_of_ne yx (Ne.symm ne))).elim
  refine ⟨lt,?_⟩; intro z xz zy
  rcases List.mem_append.mp (h.2.1 z) with a | b
  · exact between z a x (.head _) xz
  · rcases List.mem_cons.mp b with rfl | b
    · exact xz.false
    rcases List.mem_cons.mp b with rfl | b
    · exact zy.false
    · exact (List.pairwise_cons.mp rest).1 z b zy

end FinPoset.JumpNumber
