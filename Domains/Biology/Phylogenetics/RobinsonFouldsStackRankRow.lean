/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackAdjacency
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPreservedNatOrder
import Mathlib.Tactic.SplitIfs

/-!
# Check one vertex's parent-and-rank conditions on TM2

The local rank must be smaller than the vertex count. Away from the root,
the selected parent must be adjacent in the original encoded graph and its
rank must be strictly smaller. Both rank payloads use the total Nat decoder.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding TM2Program
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **The first nine stacks answer one adjacency query.**

Source: derived here. -/
def rankAdjacencyStacks (k : Fin 18 ↪ K) : Fin 9 ↪ K where
  toFun i := k (Fin.castLE (by decide : 9 ≤ 18) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 18 => j.val) (k.injective h))

/-- **Join a pair of rank/count inputs to the five comparison scratch stacks.** The three
numeric inputs in this workspace start at stack 9.

Source: derived here. -/
def rankOrderStacks (k : Fin 18 ↪ K) (a b : Fin 3) (hab : a ≠ b) : Fin 7 ↪ K where
  toFun i := k ⟨if i.val = 0 then 9 + a.val else if i.val = 1 then 9 + b.val else 11 + i.val, by
    split_ifs <;> omega⟩
  inj' := by
    intro i j he
    have hne : a.val ≠ b.val := fun he => hab (Fin.ext he)
    have h := congrArg (fun q : Fin 18 => q.val) (k.injective he)
    change (if i.val = 0 then 9 + a.val else if i.val = 1 then 9 + b.val else 11 + i.val) =
      (if j.val = 0 then 9 + a.val else if j.val = 1 then 9 + b.val else 11 + j.val) at h
    apply Fin.ext
    split_ifs at h <;> omega

/-- **Check the local rank and parent inequalities in the original graph.**

Source: derived here. -/
noncomputable def stackRankRow (k : Fin 18 ↪ K) : Program K Bool :=
  bind (equalWord (k 0) (k 12) (k 3) (k 4)) fun atRoot =>
    bind (preservedNatOrder (rankOrderStacks k 0 2 (by decide))) fun bounded =>
      bind (preservedNatOrder (rankOrderStacks k 1 0 (by decide))) fun descends =>
        bind (stackAdjacency (rankAdjacencyStacks k)) fun adjacent =>
          pure (decide (bounded = .lt) && (atRoot || (adjacent && decide (descends = .lt))))

private theorem decoded_vertex_word_eq {n : ℕ} (a b : Fin n) :
    encodeNat a.val = encodeNat b.val ↔ a = b := by
  constructor
  · intro h
    apply Fin.ext
    simpa only [decode_encodeNat] using congrArg decodeNat h
  · rintro rfl
    rfl

/-- **The actual run checks exactly one `IsTreeShape` row.** The queried vertex and parent
words are consumed. The normalized key table, rank payloads, count and root are preserved.

Source: derived here. -/
theorem stackRankRow_run (k : Fin 18 ↪ K) (S : Store K) (t : TreeCode)
    (v parent root : Fin t.1.length)
    (h0 : S (k 0) = encodeNat v.val) (h1 : S (k 1) = encodeNat parent.val)
    (h6 : S (k 6) = bitEncode (t.2.map undirectedEdgeKey))
    (h11 : S (k 11) = encodeNat t.1.length) (h12 : S (k 12) = encodeNat root.val)
    (he : ∀ i : Fin 18, i ≠ 0 → i ≠ 1 → i ≠ 6 → i ≠ 9 → i ≠ 10 → i ≠ 11 → i ≠ 12 →
      S (k i) = []) :
    let W := (S (k 0)).length + (S (k 1)).length + (S (k 6)).length +
      (S (k 9)).length + (S (k 10)).length + (S (k 11)).length
    Works (stackRankRow k) ((W + 1) * (8 * W + 11) + 30 * W + 60) S
      (some (decide (decodeNat (S (k 9)) < t.1.length ∧
        (v = root ∨ ((graph t).Adj v parent ∧ decodeNat (S (k 10)) < decodeNat (S (k 9))))),
        setTwo S (k 0) (k 1) [] [])) := by
  let a := k 0
  let b := k 1
  let table := k 6
  let depth := k 9
  let lower := k 10
  let vertices := k 11
  let anchor := k 12
  let N := (S a).length + (S b).length
  let L := (S table).length
  let W := (S a).length + (S b).length + (S table).length +
    (S depth).length + (S lower).length + (S vertices).length
  let P := equalWord a anchor (k 3) (k 4)
  let Q := preservedNatOrder (rankOrderStacks k 0 2 (by decide))
  let R := preservedNatOrder (rankOrderStacks k 1 0 (by decide))
  let A := stackAdjacency (rankAdjacencyStacks k)
  let F (eq : Bool) (less down : Ordering) (adj : Bool) : Program K Bool :=
    pure (decide (less = .lt) && (eq || (adj && decide (down = .lt))))
  let C (eq : Bool) := bind Q fun less => bind R fun down => bind A (F eq less down)
  let eq := decide (v = root)
  let less := compare (decodeNat (S depth)) t.1.length
  let down := compare (decodeNat (S lower)) (decodeNat (S depth))
  let adj := decide ((graph t).Adj v parent)
  let T := setTwo S a b [] []
  have hP : Works P (3 * (S a).length + 3) S (some (eq, S)) := by
    have hd : Distinct4 a anchor (k 3) (k 4) :=
      ⟨k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide),
        k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide)⟩
    have h := equalWord_run a anchor (k 3) (k 4) hd S
      (he _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (he _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hr : S a = S anchor ↔ v = root := by
      rw [show S a = encodeNat v.val from h0, show S anchor = encodeNat root.val from h12]
      exact decoded_vertex_word_eq v root
    simpa only [hr] using h
  have hscratch (i : Fin 18) (hi : 13 ≤ i.val) : S (k i) = [] := by
    have hne (j : Fin 18) (hj : j.val < 13) : i ≠ j := by
      intro h
      have hh := congrArg (fun v : Fin 18 => v.val) h
      omega
    exact he i (hne 0 (by decide)) (hne 1 (by decide)) (hne 6 (by decide))
      (hne 9 (by decide)) (hne 10 (by decide)) (hne 11 (by decide)) (hne 12 (by decide))
  have hQ : Works Q (5 * ((S depth).length + (S vertices).length) + 13) S (some (less, S)) := by
    have h := preservedNatOrder_run (rankOrderStacks k 0 2 (by decide)) S
      (hscratch 13 (by decide)) (hscratch 14 (by decide)) (hscratch 15 (by decide))
      (hscratch 16 (by decide)) (hscratch 17 (by decide))
    change Works Q (5 * ((S depth).length + (S vertices).length) + 13) S
      (some (compare (decodeNat (S depth)) (decodeNat (S vertices)), S)) at h
    simpa only [show S vertices = encodeNat t.1.length from h11, decode_encodeNat] using h
  have hR : Works R (5 * ((S lower).length + (S depth).length) + 13) S
      (some (down, S)) :=
    preservedNatOrder_run (rankOrderStacks k 1 0 (by decide)) S
      (hscratch 13 (by decide)) (hscratch 14 (by decide)) (hscratch 15 (by decide))
      (hscratch 16 (by decide)) (hscratch 17 (by decide))
  have hAdjScratch (i : Fin 9) (h0 : i ≠ 0) (h1 : i ≠ 1) (h6 : i ≠ 6) :
      S (rankAdjacencyStacks k i) = [] := by
    let j : Fin 18 := Fin.castLE (by decide : 9 ≤ 18) i
    have lift (x : Fin 9) (hne : i ≠ x) : j ≠ Fin.castLE (by decide : 9 ≤ 18) x :=
      fun h => hne (Fin.ext (congrArg (fun y : Fin 18 => y.val) h))
    have hhigh (x : Fin 18) (hx : 9 ≤ x.val) : j ≠ x := by
      intro h
      have eq := congrArg (fun y : Fin 18 => y.val) h
      have hi := i.isLt
      change i.val = x.val at eq
      omega
    exact he j (lift 0 h0) (lift 1 h1) (lift 6 h6) (hhigh 9 (by decide))
      (hhigh 10 (by decide)) (hhigh 11 (by decide)) (hhigh 12 (by decide))
  let adjCost := (L + 1) * (2 * L + 6 * N + 11) + 3 * L + 12 * N + 24
  have hA : Works A adjCost S (some (adj, T)) :=
    stackAdjacency_run (rankAdjacencyStacks k) S t v parent h0 h1 h6 hAdjScratch
  have h := bind_some (q := C) hP
    (bind_some (q := fun less => bind R fun down => bind A (F eq less down)) hQ
    (bind_some (q := fun down => bind A (F eq less down)) hR
      (bind_some (q := F eq less down) hA
        (pure_run (decide (less = .lt) && (eq || (adj && decide (down = .lt)))) T))))
  have hAnswer : (decide (less = .lt) && (eq || (adj && decide (down = .lt)))) =
      decide (decodeNat (S depth) < t.1.length ∧
        (v = root ∨ ((graph t).Adj v parent ∧ decodeNat (S lower) < decodeNat (S depth)))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [less, eq, adj, down, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Nat.compare_eq_lt]
  rw [hAnswer] at h
  have hmul : (L + 1) * (2 * L + 6 * N + 11) ≤ (W + 1) * (8 * W + 11) := by
    apply Nat.mul_le_mul <;> dsimp [W, L, N] <;> omega
  have htime : 3 * (S a).length + 3 + (5 * ((S depth).length + (S vertices).length) + 13 +
      (5 * ((S lower).length + (S depth).length) + 13 + (adjCost + 1))) ≤
      (W + 1) * (8 * W + 11) + 30 * W + 60 := by
    dsimp only [adjCost]
    have hlinear : 3 * (S a).length + 5 * ((S depth).length + (S vertices).length) +
        5 * ((S lower).length + (S depth).length) + 3 * L + 12 * N ≤ 30 * W := by
      dsimp [W, L, N]
      omega
    omega
  exact h.mono htime

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
