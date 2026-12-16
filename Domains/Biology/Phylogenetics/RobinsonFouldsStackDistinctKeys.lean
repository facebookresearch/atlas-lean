/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackEdgeKeyList
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDistinctFrames

/-!
# Check the uniqueness of undirected edge keys on TM2

Build the key list, and scan a copy for duplicates. The canonical and reversed
orientations have the same encoding, so either kind of repeated input edge is
rejected. The original canonical key list remains available for adjacency
queries on success.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **The first ten stacks write the canonical key list.**

Source: derived here. -/
def keyWriterStacks (k : Fin 17 ↪ K) : Fin 10 ↪ K where
  toFun i := k (Fin.castLE (by decide : 10 ≤ 17) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 17 => j.val) (k.injective h))

/-- **Use the seven remaining stacks to check the key-list copy.**

Source: derived here. -/
def keyCheckerStacks (k : Fin 17 ↪ K) : Fin 7 ↪ K where
  toFun i := k ⟨10 + i.val, by omega⟩
  inj' := by
    intro a b h
    have he := congrArg (fun j : Fin 17 => j.val) (k.injective h)
    change 10 + a.val = 10 + b.val at he
    exact Fin.ext (by omega)

/-- **Build the ordered key table and reject duplicate undirected edges.**

Source: derived here. -/
noncomputable def stackDistinctEdgeKeys (k : Fin 17 ↪ K) : Program K Unit :=
  bind (stackEdgeKeyList (keyWriterStacks k)) fun _ =>
    bind (copy (k 2) (k 10) (k 8)) fun _ => distinctFrames (keyCheckerStacks k)

/-- **The duplicate scan cost as a function of the two column lengths.**

Source: derived here. -/
def edgeKeyScanCost (N : ℕ) : ℕ := (N + 1) * ((N + 1) * (5 * N + 8) + (4 * N + 10))

private theorem edgeKeyScanCost_mono : Monotone edgeKeyScanCost := by
  intro a b h
  unfold edgeKeyScanCost
  exact Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega))

/-- **Actual bounded run for edge-key generation and uniqueness.** This component takes
canonical columns from `projectNatPairs`. It leaves the unique key list on stack 2. Any
same-orientation or reversed duplicate is rejected by the exact list predicate.

Source: derived here. -/
theorem stackDistinctEdgeKeys_run (k : Fin 17 ↪ K) (S : Store K) (edges : List (ℕ × ℕ))
    (hl : S (k 6) = bitEncode (edges.map Prod.fst))
    (hr : S (k 7) = bitEncode (edges.map Prod.snd))
    (he : ∀ i : Fin 17, i ≠ 6 → i ≠ 7 → S (k i) = []) :
    let B := (S (k 6)).length + (S (k 7)).length
    Works (stackDistinctEdgeKeys k)
      ((edges.length + 1) * (10 * B + 20) + (2 * B + 1) + (4 * B + 2) + edgeKeyScanCost (2 * B)) S
      (if (edges.map undirectedEdgeKey).Nodup then some ((),
        update (setTwo S (k 6) (k 7) [] []) (k 2) (bitEncode (edges.map undirectedEdgeKey)))
        else none) := by
  let keys := edges.map undirectedEdgeKey
  let words := keys.map (bitEncode (α := ℕ × ℕ))
  let raw := bitEncode keys
  let a := k 6
  let b := k 7
  let dst := k 2
  let copyDst := k 10
  let tmp := k 8
  let B := (S a).length + (S b).length
  let U := update (setTwo S a b [] []) dst raw
  let T := update U copyDst raw
  let C := copy dst copyDst tmp
  let Q := distinctFrames (keyCheckerStacks k)
  have hwrite (i : Fin 10) (h6 : i ≠ 6) (h7 : i ≠ 7) : S (keyWriterStacks k i) = [] := by
    let j : Fin 17 := Fin.castLE (by decide : 10 ≤ 17) i
    have h₆ : j ≠ 6 := by
      intro h
      exact h6 (Fin.ext (congrArg (fun x : Fin 17 => x.val) h))
    have h₇ : j ≠ 7 := by
      intro h
      exact h7 (Fin.ext (congrArg (fun x : Fin 17 => x.val) h))
    exact he j h₆ h₇
  have hp : Works (stackEdgeKeyList (keyWriterStacks k))
      ((edges.length + 1) * (10 * B + 20) + (2 * B + 1)) S (some ((), U)) :=
    stackEdgeKeyList_run (keyWriterStacks k) S edges hl hr hwrite
  have hU {i : Fin 17} (h6 : i ≠ 6) (h7 : i ≠ 7) (h2 : i ≠ 2) : U (k i) = S (k i) := by
    simp only [U, setTwo, a, b, dst, update_of_ne (k.injective.ne h6),
      update_of_ne (k.injective.ne h7), update_of_ne (k.injective.ne h2)]
  have hud : U dst = raw := update_self _ _ _
  have hut : U tmp = [] := (hU (by decide) (by decide) (by decide)).trans
    (he _ (by decide) (by decide))
  have huc : U copyDst = [] := (hU (by decide) (by decide) (by decide)).trans
    (he _ (by decide) (by decide))
  have hc : Works C (2 * raw.length + 2) U (some ((), T)) := by
    have h := copy_run dst copyDst tmp (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) U hut
    simpa only [hud, huc, List.append_nil] using h
  have hT : T copyDst = raw := update_self _ _ _
  have hT' (i : Fin 7) (hi : i ≠ 0) : T (keyCheckerStacks k i) = [] := by
    let j : Fin 17 := ⟨10 + i.val, by omega⟩
    have hj (n : Fin 17) (hn : n.val < 10) : j ≠ n := by
      intro h
      have hh := congrArg (fun x : Fin 17 => x.val) h
      change 10 + i.val = n.val at hh
      omega
    have hj10 : j ≠ 10 := by
      intro h
      have hh := congrArg (fun x : Fin 17 => x.val) h
      change 10 + i.val = 10 at hh
      exact hi (Fin.ext (by omega))
    change T (k j) = []
    exact (update_of_ne (k.injective.ne hj10) _ _).trans
      ((hU (hj 6 (by decide)) (hj 7 (by decide)) (hj 2 (by decide))).trans
        (he j (hj 6 (by decide)) (hj 7 (by decide))))
  have hQ := distinctFrames_run (keyCheckerStacks k) T words hT hT'
  have hstate : update T copyDst [] = U := by
    unfold T
    rw [update_idem, ← huc, update_eq_self]
  have hn : words.Nodup ↔ keys.Nodup :=
    List.nodup_map_iff (fun _ _ h => by
      simpa only [bitDecode_bitEncode, Option.some.injEq] using
        congrArg (bitDecode (α := ℕ × ℕ)) h)
  change Works Q (edgeKeyScanCost (T copyDst).length) T
    (if words.Nodup then some ((), update T copyDst []) else none) at hQ
  have hQ' : Works Q (edgeKeyScanCost raw.length) T
      (if keys.Nodup then some ((), U) else none) := by
    simpa only [hT, hstate, hn] using hQ
  have hfull := bind_some (q := fun _ : Unit => bind C fun _ => Q) hp
    (bind_some (q := fun _ : Unit => Q) hc hQ')
  have hraw : raw.length ≤ 2 * B := by
    have h := edgeKeyList_length_le edges
    rw [← hl, ← hr] at h
    exact h
  have hs := edgeKeyScanCost_mono hraw
  have hb : (edges.length + 1) * (10 * B + 20) + (2 * B + 1) +
        (2 * raw.length + 2 + edgeKeyScanCost raw.length) ≤
      (edges.length + 1) * (10 * B + 20) + (2 * B + 1) + (4 * B + 2) +
        edgeKeyScanCost (2 * B) := by omega
  exact hfull.mono hb

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
