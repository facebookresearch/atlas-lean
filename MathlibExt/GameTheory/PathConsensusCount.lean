/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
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

/-! ## The consensus game on a path -/

/-- **Loss of a vertex in the consensus game on a path.** The vertices are $0,\dots,m-1$, and
$i$ and $j$ are neighbours when $i+1=j$ or $j+1=i$. For a profile $b$ of bits, the loss of $i$ is
the number of neighbours $j$ with $b_j\ne b_i$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.7, p. 88, defines the consensus game on a finite
undirected graph, with loss the number of disagreeing neighbours. Here the graph is a path. -/
def loss {m : ℕ} (b : Fin m → Bool) (i : Fin m) : ℕ :=
  #{j | (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ b j ≠ b i}

/-- **Pure Nash equilibrium of the consensus game on a path.** No vertex strictly lowers its loss
by switching its bit; a tie between staying and switching is allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.7, p. 88, gives the consensus game. -/
def IsPureNash {m : ℕ} (b : Fin m → Bool) : Prop :=
  ∀ i, loss b i ≤ loss (Function.update b i (!b i)) i

instance {m : ℕ} : DecidablePred (IsPureNash (m := m)) := fun b => by
  unfold IsPureNash loss; infer_instance

private theorem nbr_card {m : ℕ} (i : Fin m) (Q : ℕ → Prop) [DecidablePred Q] :
    #{j : Fin m | (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ Q j.val} =
      (if i.val + 1 < m ∧ Q (i.val + 1) then 1 else 0) +
        (if 0 < i.val ∧ Q (i.val - 1) then 1 else 0) := by
  rw [card_filter, Fin.sum_univ_eq_sum_range
    (fun j => if (i.val + 1 = j ∨ j + 1 = i.val) ∧ Q j then 1 else 0)]
  have split : ∀ j ∈ range m, (if (i.val + 1 = j ∨ j + 1 = i.val) ∧ Q j then 1 else 0) =
      (if i.val + 1 = j then (if Q j then 1 else 0) else 0) +
        (if i.val - 1 = j then (if 0 < i.val ∧ Q j then 1 else 0) else 0) := by
    intro j _
    by_cases a : i.val + 1 = j <;> by_cases c : i.val - 1 = j <;> by_cases q : Q j <;>
      simp only [a, c, q, true_or, and_true, and_false, ↓reduceIte, false_or] <;>
      split_ifs <;> omega
  rw [sum_congr rfl split, sum_add_distrib, sum_ite_eq, sum_ite_eq]
  simp only [mem_range]
  by_cases h1 : i.val + 1 < m <;> by_cases h2 : 0 < i.val <;> simp [h1, h2] <;> omega

/-- The edge disagreements of a profile, as a function on indices (with value `false` beyond the
last edge). -/
private def edgeBit {m : ℕ} (b : Fin m → Bool) (k : ℕ) : Bool :=
  if h : k + 1 < m then b ⟨k, by omega⟩ != b ⟨k + 1, h⟩ else false

private theorem flip_loss {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    loss (Function.update b i (!b i)) i =
      #{j | (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ b j = b i} := by
  unfold loss; congr 1; apply filter_congr; intro j _
  constructor
  · rintro ⟨adj, ne⟩
    have ji : j ≠ i := by rintro rfl; omega
    refine ⟨adj, ?_⟩; simpa [Function.update_of_ne ji] using ne
  · rintro ⟨adj, eq⟩
    have ji : j ≠ i := by rintro rfl; omega
    refine ⟨adj, ?_⟩; simp [Function.update_of_ne ji, eq]

private theorem pureNash_iff (n : ℕ) (b : Fin (n + 3) → Bool) :
    IsPureNash b ↔ edgeBit b 0 = false ∧ edgeBit b (n + 1) = false ∧
      ∀ k < n + 1, edgeBit b k = false ∨ edgeBit b (k + 1) = false := by
  let g : ℕ → Bool := fun j => if h : j < n + 3 then b ⟨j, h⟩ else false
  have gb (j : Fin (n + 3)) : b j = g j.val := by simp [g]
  have eg (k : ℕ) (h : k + 1 < n + 3) : edgeBit b k = (g k != g (k + 1)) := by
    simp [edgeBit, g, h, show k < n + 3 by omega]
  have key (i : Fin (n + 3)) : loss b i ≤ loss (Function.update b i (!b i)) i ↔
      (if i.val + 1 < n + 3 ∧ g (i.val + 1) ≠ g i.val then 1 else 0) +
          (if 0 < i.val ∧ g (i.val - 1) ≠ g i.val then 1 else 0) ≤
        (if i.val + 1 < n + 3 ∧ g (i.val + 1) = g i.val then 1 else 0) +
          (if 0 < i.val ∧ g (i.val - 1) = g i.val then 1 else 0) := by
    rw [flip_loss]; unfold loss; simp only [gb]
    rw [nbr_card i (fun j => g j ≠ g i.val), nbr_card i (fun j => g j = g i.val)]
  clear_value g
  unfold IsPureNash; simp only [key]
  rw [eg 0 (by omega), eg (n + 1) (by omega)]
  constructor
  · intro h
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · have h0 := h ⟨0, by omega⟩
      simp only [show 0 + 1 < n + 3 by omega, lt_irrefl, false_and, ↓reduceIte, add_zero,
        true_and] at h0
      generalize g 0 = x at *; generalize g (0 + 1) = y at *
      cases x <;> cases y <;> simp_all
    · have h1 := h ⟨n + 2, by omega⟩
      simp only [show ¬ (n + 2 + 1 < n + 3) by omega, show 0 < n + 2 by omega, false_and,
        ↓reduceIte, zero_add, true_and, show n + 2 - 1 = n + 1 by omega] at h1
      generalize g (n + 1) = x at *; generalize g (n + 2) = y at *
      cases x <;> cases y <;> simp_all
    · rw [eg k (by omega), eg (k + 1) (by omega)]
      have hk1 := h ⟨k + 1, by omega⟩
      simp only [show k + 1 + 1 < n + 3 by omega, show 0 < k + 1 by omega, true_and,
        show k + 1 - 1 = k by omega] at hk1
      generalize g k = x at *; generalize g (k + 1) = y at *; generalize g (k + 1 + 1) = z at *
      cases x <;> cases y <;> cases z <;> simp_all
  · rintro ⟨h0, h1, hk⟩ i
    obtain ⟨i, hi⟩ := i
    simp only
    rcases Nat.lt_or_ge 0 i with ipos | izero
    · rcases Nat.lt_or_ge (i + 1) (n + 3) with ilt | ige
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have := hk k (by omega)
        rw [eg k (by omega), eg (k + 1) (by omega)] at this
        simp only [ilt, ipos, true_and, show k + 1 - 1 = k by omega]
        generalize g k = x at *; generalize g (k + 1) = y at *; generalize g (k + 1 + 1) = z at *
        cases x <;> cases y <;> cases z <;> simp_all
      · obtain rfl : i = n + 2 := by omega
        simp only [show ¬ (n + 2 + 1 < n + 3) by omega, ipos, false_and, ↓reduceIte, zero_add,
          true_and, show n + 2 - 1 = n + 1 by omega]
        generalize g (n + 1) = x at *; generalize g (n + 2) = y at *
        cases x <;> cases y <;> simp_all
    · obtain rfl : i = 0 := by omega
      simp only [show 0 + 1 < n + 3 by omega, lt_irrefl, false_and, ↓reduceIte, add_zero,
        true_and]
      generalize g 0 = x at *; generalize g (0 + 1) = y at *
      cases x <;> cases y <;> simp_all

private theorem realize_length (c : Bool) (e : List Bool) :
    (realize c e).length = e.length + 1 := by
  induction e generalizing c with
  | nil => rfl
  | cons q e ih => simp [realize, ih]

private theorem realize_zero (c : Bool) (e : List Bool) : (realize c e).getD 0 false = c := by
  cases e <;> rfl

private theorem realize_succ (c : Bool) (e : List Bool) (k : ℕ) (hk : k < e.length) :
    (realize c e).getD (k + 1) false = ((realize c e).getD k false != e.getD k false) := by
  induction e generalizing c k with
  | nil => simp at hk
  | cons q e ih =>
    cases k with
    | zero => simp only [realize, List.getD_cons_succ, List.getD_cons_zero, realize_zero]
              cases c <;> cases q <;> rfl
    | succ k =>
      simp only [realize, List.getD_cons_succ]
      exact ih _ k (by simpa using hk)

/-- **Exact count of pure Nash equilibria of the consensus game on a path.** On the path with
vertices $0,\dots,n+2$, exactly $2F_{n+2}$ bit profiles are pure Nash equilibria, where $F_0=0$
and $F_1=1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.7, p. 88, gives the consensus game. The equilibrium
count for paths is proved here. -/
theorem card_isPureNash (n : ℕ) :
    #{b : Fin (n + 3) → Bool | IsPureNash b} = 2 * Nat.fib (n + 2) := by
  classical
  rw [← (count n).2]
  let E : List Bool → List Bool := fun w => false :: (w ++ [false])
  let prof : Bool × List Bool → Fin (n + 3) → Bool :=
    fun z k => (realize z.1 (E z.2)).getD k.val false
  have gD (l : List Bool) (k : ℕ) (h : k < l.length) : l.getD k false = l[k] := by
    simp [List.getD_eq_getElem?_getD, h]
  have Elen (w : List Bool) (hw : w.length = n) : (E w).length = n + 2 := by simp [E, hw]
  have edge (c : Bool) (w : List Bool) (hw : w.length = n) (k : ℕ) (hk : k < n + 2) :
      edgeBit (prof (c, w)) k = (E w).getD k false := by
    simp only [edgeBit, show k + 1 < n + 3 by omega, ↓reduceDIte, prof]
    rw [realize_succ c (E w) k (by rw [Elen w hw]; exact hk)]
    generalize (realize c (E w)).getD k false = x; generalize (E w).getD k false = y
    cases x <;> cases y <;> rfl
  symm
  apply card_bij (fun z _ => prof z)
  · rintro ⟨c, w⟩ hz
    obtain ⟨wl, -, -, ch⟩ := ((count n).1 w).mp (mem_product.mp hz).2
    simp only [mem_filter, mem_univ, true_and]
    rw [pureNash_iff, edge c w wl 0 (by omega), edge c w wl (n + 1) (by omega)]
    refine ⟨by simp [E], by simp [E, List.getD_eq_getElem?_getD, wl], fun k hk => ?_⟩
    rw [edge c w wl k (by omega), edge c w wl (k + 1) (by omega),
      gD _ _ (by rw [Elen w wl]; omega), gD _ _ (by rw [Elen w wl]; omega)]
    exact (bitOK _ _).mp (List.isChain_iff_getElem.mp (show (E w).IsChain localOK from ch) k
      (by rw [Elen w wl]; omega))
  · rintro ⟨c, w⟩ hz ⟨c', w'⟩ hz' h
    have wl := (((count n).1 w).mp (mem_product.mp hz).2).1
    have wl' := (((count n).1 w').mp (mem_product.mp hz').2).1
    have L : realize c (E w) = realize c' (E w') := by
      apply List.ext_getElem
      · simp [realize_length, Elen _ wl, Elen _ wl']
      · intro k h1 h2
        have := congrFun h ⟨k, by rw [realize_length, Elen _ wl] at h1; omega⟩
        simp only [prof] at this; rwa [gD _ _ h1, gD _ _ h2] at this
    have first : c = c' := by have := congrArg List.head? L; simpa [E, realize] using this
    have rest := congrArg cuts L; simp only [E, invertProfile, List.cons.injEq, true_and] at rest
    exact Prod.ext first (List.append_cancel_right rest)
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    obtain ⟨h0, h1, hk⟩ := (pureNash_iff n b).mp hb
    let w := List.ofFn (fun k : Fin n => edgeBit b (k.val + 1))
    have wl : w.length = n := by simp [w]
    have Ew (k : ℕ) (hk : k < n + 2) : (E w).getD k false = edgeBit b k := by
      rcases k with _ | k
      · simp [E, h0]
      · simp only [E, List.getD_cons_succ]
        by_cases kn : k < n
        · simp [w, List.getD_eq_getElem?_getD, kn, List.getElem?_append_left (by rw [wl]; exact kn)]
        · obtain rfl : k = n := by omega
          simp [List.getD_eq_getElem?_getD, wl, h1]
    refine ⟨(b ⟨0, by omega⟩, w), ?_, ?_⟩
    · refine mem_product.mpr ⟨by cases b ⟨0, by omega⟩ <;> simp, ((count n).1 w).mpr ⟨wl, ?_⟩⟩
      refine ⟨by decide, by decide, List.isChain_iff_getElem.mpr fun k hk1 => ?_⟩
      change k + 1 < (E w).length at hk1
      rw [Elen w wl] at hk1
      have := hk k (by omega)
      rw [← Ew k (by omega), ← Ew (k + 1) (by omega), gD _ _ (by rw [Elen w wl]; omega),
        gD _ _ (by rw [Elen w wl]; omega)] at this
      exact (bitOK _ _).mpr this
    · funext ⟨k, hk⟩
      change (realize _ (E w)).getD k false = b ⟨k, hk⟩
      induction k with
      | zero => exact realize_zero _ _
      | succ k ih =>
        rw [realize_succ _ _ k (by rw [Elen w wl]; omega), ih (by omega), Ew k (by omega)]
        simp only [edgeBit, hk, ↓reduceDIte]
        generalize b ⟨k, _⟩ = x; generalize b ⟨k + 1, hk⟩ = y
        cases x <;> cases y <;> rfl

end MathlibExt.GameTheory.PathConsensusCount
