/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Preorder.Chain
import Mathlib.Tactic

/-! # Pure equilibria of the binary consensus game on a path -/

@[expose] public section
namespace MathlibExt.GameTheory.PathConsensusCount

open Finset

private def localOK (a b : Bool) := a.toNat + b.toNat ≤ (!a).toNat + (!b).toNat

private theorem bitOK (a b : Bool) : localOK a b ↔ a=false ∨ b=false := by
  cases a <;> cases b <;> unfold localOK <;> decide

/-- **Equilibrium test in path-edge coordinates.** Record an edge as true when its endpoints
choose different bits. With at least three vertices write the edge string as a first edge,
a list of internal edges, and a last edge. A vertex pays the count of its disagreeing
neighbors. Equilibrium permits a tie between staying and flipping. The first vertex's bit
and this edge string determine all vertex choices, without restricting any edge pattern.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.7, p. 88, defines disagreement costs
on an undirected graph. This path representation is defined here. -/
def Equilibrium (l : Bool) (w : List Bool) (r : Bool) :=
  l.toNat ≤ (!l).toNat ∧ r.toNat ≤ (!r).toNat ∧
    (l::(w++[r])).IsChain (fun x y => x.toNat + y.toNat ≤ (!x).toNat + (!y).toNat)

private theorem prepend (w : List Bool) : (false::w).IsChain localOK ↔ w.IsChain localOK := by
  cases w with
  | nil => simp
  | cons x w => simp [List.isChain_cons_cons, bitOK]

/-- **Stable cuts are precisely separated internal edges.** In the binary consensus game
on a path of $n+3$ vertices, neither terminal edge may disagree and two consecutive internal
edges may not both disagree. These conditions are necessary and sufficient for stability
under every single-vertex flip. In particular equally good flips do not disqualify a profile.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.7, p. 88, gives the consensus game.
The path characterization is proved here. -/
theorem stable_iff (l r : Bool) (w : List Bool) : Equilibrium l w r ↔
    l=false ∧ r=false ∧ w.IsChain (fun a b => a=false ∨ b=false) := by
  have adj : localOK = fun a b => a=false ∨ b=false :=
    funext fun a => funext fun b => propext (bitOK a b)
  change (_ ∧ _ ∧ List.IsChain localOK _) ↔ _
  have aug : (false::(w++[false])).IsChain localOK ↔ w.IsChain localOK := by
    rw [prepend, List.isChain_append]; simp [bitOK]
  rw [← adj]; cases l <;> cases r <;> simp [aug]

private def addBit (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩
private def pairBit : List Bool ↪ List Bool := (addBit false).trans (addBit true)

private theorem addE (b : Bool) (w : List Bool) : addBit b w = b::w := rfl
private theorem pairE (w : List Bool) : pairBit w = true::false::w := rfl

/-- **Equilibrium cut words.** For a path with $n+3$ vertices this is the finite set of
possible internal disagreement words of length $n$. The two terminal edges are recorded
separately and must agree in equilibrium; the arbitrary first vertex bit is not part of the
word. The empty internal word is included for the three-vertex path.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.7, p. 88, specifies the local game.
The path cut-word family is defined here. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false],[true]}
  | n + 2 => (words (n + 1)).map ⟨List.cons false, fun _ _ h => (List.cons.inj h).2⟩ ∪
      (words n).map ⟨fun w => true::false::w, fun _ _ h => (List.cons.inj (List.cons.inj h).2).2⟩

private theorem recWords (n : ℕ) : words (n + 2) =
    (words (n + 1)).map (addBit false) ∪ (words n).map pairBit := rfl

private theorem mem_words (n : ℕ) (w : List Bool) :
    w ∈ words n ↔ w.length=n ∧ w.IsChain localOK := by
  induction n using Nat.twoStepInduction generalizing w with
  | zero => simp [words]; grind
  | one => cases w with
    | nil => simp [words]
    | cons a w => cases a <;> cases w <;> simp [words]
  | more n ih ih' =>
    rw [recWords]
    cases w with
    | nil => simp [addE, pairE]
    | cons a w =>
      cases a with
      | false => simp [addE, pairE, ih', prepend]
      | true => cases w with
        | nil => simp [addE, pairE]
        | cons b w => cases b <;>
            simp [addE, pairE, ih, List.isChain_cons_cons, bitOK, prepend]

/-- **Exact path equilibrium count.** Including the independent choice of the first vertex
bit, the binary path consensus game on $n+3$ vertices has $2F_{n+2}$ pure equilibrium
profiles, where $F_0=0$ and $F_1=1$. Internal words in the enumeration are exactly the
stable length-$n$ words; the two color choices are counted separately even for the word
with no disagreements.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.7, p. 88, gives binary consensus.
The equilibrium count for paths is proved here. -/
theorem count (n : ℕ) : (∀ w, w ∈ words n ↔ w.length=n ∧ Equilibrium false w false) ∧
    (({false, true} : Finset Bool) ×ˢ words n).card = 2 * Nat.fib (n + 2) := by
  have cardinal (k : ℕ) : (words k).card = Nat.fib (k + 2) := by
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k h h' =>
      have dis : Disjoint ((words (k + 1)).map (addBit false)) ((words k).map pairBit) := by
        apply disjoint_left.mpr; rintro w a b
        obtain ⟨x, _, rfl⟩ := mem_map.mp a; obtain ⟨y, _, eq⟩ := mem_map.mp b
        exact Bool.noConfusion (List.cons.inj eq).1
      rw [recWords, card_union_of_disjoint dis, card_map, card_map, h, h',
        Nat.fib_add_two (n := k + 2), add_comm]
  refine ⟨?_, by simp [cardinal]⟩; intro w; rw [mem_words, stable_iff]
  have adj : localOK = fun a b => a=false ∨ b=false :=
    funext fun a => funext fun b => propext (bitOK a b)
  simp [adj]

/-- **Vertex profile for an initial color and cuts.** The list starts at the specified bit;
each true edge changes the bit and each false edge retains it. The list has one more vertex
than there are edges, including an isolated vertex for the empty edge list.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.7, p. 88, assigns bits to vertices.
The path realization is defined here. -/
def realize (b : Bool) : List Bool → List Bool
  | [] => [b]
  | q::w => b::realize (if q then !b else b) w

private def cuts : List Bool → List Bool
  | a::b::w => (a != b)::cuts (b::w)
  | _ => []

private theorem invertProfile (b : Bool) (w : List Bool) : cuts (realize b w)=w := by
  induction w generalizing b with
  | nil => rfl
  | cons q w ih =>
    have step (s : Bool) : cuts (b::realize s w) = (b != s)::cuts (realize s w) := by
      cases w <;> rfl
    rw [realize, step, ih]; cases b <;> cases q <;> rfl

/-- **Distinct equilibrium vertex profiles.** For $n+3$ vertices, the set of actual bit
lists obtained from the stable edge words with both endpoints agreeing has exactly
$2F_{n+2}$ members. The enumeration is injective also on the initial vertex color.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.7, p. 88, defines the original
binary game. The distinct vertex-profile count is proved here. -/
theorem profile_count (n : ℕ) : let profiles := ({false, true} : Finset Bool) ×ˢ words n
    (profiles.image (fun z => realize z.1 (false::(z.2++[false])))).card = 2 * Nat.fib (n + 2) := by
  intro profiles; rw [card_image_of_injective]
  · exact (count n).2
  · rintro ⟨b, w⟩ ⟨c, v⟩ h
    change realize b (false::(w++[false])) = realize c (false::(v++[false])) at h
    have first : b=c := by have := congrArg List.head? h; simpa [realize] using this
    have rest := congrArg cuts h; simp only [invertProfile, List.cons.injEq, true_and] at rest
    exact Prod.ext first (List.append_cancel_right rest)

end MathlibExt.GameTheory.PathConsensusCount
