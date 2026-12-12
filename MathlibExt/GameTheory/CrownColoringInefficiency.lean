/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.GameTheory.StrategicGame
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Excess colors at strict equilibria on crown graphs

Each color has a side bit and an index, so the palette has exactly as many labels as the
board has vertices. Efficiency here refers to the number of colors in a proper coloring.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.CrownColoring

open Finset SimpleGraph

/-- **A crown graph with two sides of equal size.**
For a natural number $k$, use a left and a right vertex at each of $k$ indices. Two vertices
are joined exactly when they are on opposite sides and have different indices. The graph
therefore has $2k$ vertices; $k=0$ gives the empty graph.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for an inefficient coloring
equilibrium. The crown graphs are a construction used here, not specified by the exercise. -/
def crown (k : ℕ) : SimpleGraph (Bool × Fin k) where
  Adj v w := v.1 ≠ w.1 ∧ v.2 ≠ w.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private abbrev V (k : ℕ) := Bool × Fin k

/-- **The color-class payoff game on a crown graph.**
For a natural size $k$, each of the $2k$ vertices simultaneously chooses one of $2k$ color
labels. A vertex earns zero if a neighbor chooses its color. Otherwise its payoff is the
cardinality of its entire color class, including the vertex itself, viewed as a real number.
Either side of a matched pair can choose any label; the two sides do not have separate palettes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 4.4.9, p. 89, displayed payoff, and Exercise 4.22,
p. 98, which asks for a counterexample. The specialization to crowns is defined here. -/
def game (k : ℕ) : StrategicGame (Bool × Fin k) (fun _ => Bool × Fin k) where
  payoff v f := by
    classical exact if ∃ w, (crown k).Adj v w ∧ f w = f v then 0
      else ((univ.filter fun w => f w = f v).card : ℝ)
  strategy_nonempty v := ⟨v⟩

/-- **Coloring a matched pair alike.**
In the crown graph with $k$ vertices on either side, for any natural $k$, give both vertices
of index $i$ the label $(\mathrm{false},i)$. This is a proper coloring from the full palette
of $2k$ labels: adjacent vertices have different indices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for an example. This particular
proper coloring is constructed here. -/
def paired (k : ℕ) : (crown k).Coloring (Bool × Fin k) :=
  .mk (fun v => (false, v.2)) fun h he => h.2 (Prod.mk.inj he).2

private lemma paired_apply {k : ℕ} (v : V k) : paired k v = (false, v.2) := rfl

private lemma paired_card (k : ℕ) : (univ.image (paired k)).card = k := by
  have he : univ.image (paired k) = univ.image (fun j : Fin k => (false, j)) := by
    ext c; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨v.2, hv⟩, fun ⟨j, hj⟩ => ⟨(false, j), hj⟩⟩
  rw [he, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]; simp

private lemma paired_pay {k} (v : V k) : (game k).payoff v (paired k) = 2 := by
  classical
  have h : ¬ ∃ w, (crown k).Adj v w ∧ paired k w = paired k v :=
    fun ⟨_, ha, he⟩ => (paired k).valid ha he.symm
  simp only [game, ite_eq_right h]
  have he : (univ.filter fun w => paired k w = paired k v) = {(false, v.2), (true, v.2)} := by
    ext ⟨b, j⟩; cases b <;> simp [paired_apply]
  rw [he]; simp

private lemma fresh_pay {k} (f : V k → V k) (v c : V k) (hf : ∀ w, f w ≠ c) :
    (game k).payoff v (Function.update f v c) = 1 := by
  classical
  let g := Function.update f v c
  have hs (w : V k) : g w = g v ↔ w = v := by
    dsimp [g]; rw [Function.update_self]; by_cases hw : w = v
    · simp [hw]
    · simp [hw, hf]
  have noConflict : ¬ ∃ w, (crown k).Adj v w ∧ g w = g v := by
    rintro ⟨w, ha, he⟩; exact ha.ne ((hs w).mp he).symm
  have single : (univ.filter fun w => g w = g v) = {v} := by ext; simp [hs]
  change (game k).payoff v g = 1
  simp only [game, ite_eq_right noConflict, single, card_singleton, Nat.cast_one]

private lemma blocked_pay {k} (f : V k → V k) (v w : V k) (ha : (crown k).Adj v w) :
    (game k).payoff v (Function.update f v (f w)) = 0 := by
  classical
  apply ite_eq_left
  exact ⟨w, ha, by rw [Function.update_self, Function.update_of_ne ha.ne.symm]⟩

/-- **Every genuine deviation from the paired coloring is strictly worse.**
On a crown with natural side size $k$, fix a vertex $v$ and a label different from its paired
color. Under the index coloring each vertex earns two. Changing just $v$'s color to a label
not used by the pairing pays one; changing to a different used label pays zero. In particular
no deviation by one vertex can gain, even with all $2k$ colors available.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for an inefficient equilibrium
in the game of Example 4.4.9. The strict deviation calculation is proved here. -/
theorem paired_deviation {k : ℕ} (v c : Bool × Fin k) (hc : c ≠ paired k v) :
    (game k).payoff v (paired k) = 2 ∧
      (game k).payoff v (Function.update (paired k) v c) = if c.1 then 1 else 0 := by
  refine ⟨paired_pay v, ?_⟩
  obtain ⟨b, j⟩ := c; cases b with
  | true => exact fresh_pay _ _ _ fun _ he => Bool.noConfusion (congrArg Prod.fst he)
  | false =>
    let w : V k := (!v.1, j)
    have ha : (crown k).Adj v w := ⟨(Bool.not_ne_self _).symm, fun hj =>
      hc (Prod.ext rfl (show v.2 = j from hj).symm)⟩
    exact blocked_pay (paired k) v w ha

private lemma paired_nash (k : ℕ) : (game k).IsNash (paired k) := by
  rw [StrategicGame.isNash_iff_update_le]; intro v c
  by_cases he : c = paired k v
  · simp [he]
  · obtain ⟨h₁, h₂⟩ := paired_deviation v c he
    rw [h₁, h₂]; cases c.1 <;> norm_num

/-- **Coloring the two sides differently.**
For a crown with natural side size $k$ and a chosen index $a$ among its $k$ indices, use only
labels $(\mathrm{false},a)$ and $(\mathrm{true},a)$, choosing the label with the vertex's own
side bit. This proper coloring is feasible in the same $2k$-label game as the paired coloring.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for a comparison with the
chromatic number. This proper two-color profile is constructed here. -/
def sides {k : ℕ} (a : Fin k) : (crown k).Coloring (Bool × Fin k) :=
  .mk (fun v => (v.1, a)) fun h he => h.1 (Prod.mk.inj he).1

private lemma side_card {k} (a : Fin k) : (univ.image (sides a)).card = 2 := by
  have eq : univ.image (sides a) = univ.image (fun b : Bool => (b, a)) := by
    ext c; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨v.1, hv⟩, fun ⟨b, hb⟩ => ⟨(b, a), hb⟩⟩
  rw [eq, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]; simp

private lemma side_pay {k : ℕ} (a : Fin k) (v : V k) : (game k).payoff v (sides a) = k := by
  classical
  have h : ¬ ∃ w, (crown k).Adj v w ∧ sides a w = sides a v :=
    fun ⟨_, ha, he⟩ => (sides a).valid ha he.symm
  simp only [game, ite_eq_right h]; congr 1
  change (univ.filter fun w : V k => (w.1, a) = (v.1, a)).card = k
  rw [card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  cases v.1 <;> simp

private lemma side_nash {k : ℕ} (hk : 2 ≤ k) (a : Fin k) : (game k).IsNash (sides a) := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  rw [StrategicGame.isNash_iff_update_le]; intro v c
  by_cases hc : c = sides a v
  · simp [hc]
  rw [side_pay]
  by_cases hj : c.2 = a
  · obtain ⟨j, hj'⟩ := exists_ne v.2
    let w : V k := (c.1, j)
    have ha : (crown k).Adj v w := ⟨fun he => hc (Prod.ext he.symm hj), hj'.symm⟩
    have hcol : sides a w = c := Prod.ext rfl hj.symm
    rw [← hcol, blocked_pay _ v w ha]; positivity
  · have hf (w : V k) : sides a w ≠ c := fun he => hj (congrArg Prod.snd he).symm
    rw [fresh_pay _ v c hf]; exact_mod_cast (by omega : 1 ≤ k)

private lemma chi_two {k : ℕ} (hk : 2 ≤ k) : (crown k).chromaticNumber = 2 := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have adj : (crown k).Adj (false, a) (true, b) :=
    ⟨Bool.false_ne_true, fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)⟩
  let C : (crown k).Coloring Bool := .mk Prod.fst fun h => h.1
  exact le_antisymm (by simpa using C.colorable.chromaticNumber_le)
    (two_le_chromaticNumber_of_adj adj)

/-- **Equilibrium color counts are unbounded even at chromatic number two.**
For every integer $k\ge2$, the crown on $2k$ vertices has chromatic number two. Coloring by
side uses exactly two colors, minimizes this count and is itself a pure equilibrium. Coloring
by index is a pure Nash equilibrium using exactly $k$ of the same $2k$ labels.
Thus for $k\ge3$ it uses more colors than necessary, and the ratio $k/2$ is unbounded as $k$
grows. Payoffs use full color-class sizes at conflict-free vertices, zero otherwise.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for one example for the game
in Example 4.4.9, p. 89. The entire family and its exact counts are proved here. -/
theorem crown_color_counts {k : ℕ} (hk : 2 ≤ k) : (crown k).chromaticNumber = 2 ∧
    (∃ a : Fin k, (univ.image (sides a)).card = 2 ∧ (game k).IsNash (sides a)) ∧
    (game k).IsNash (paired k) ∧ (univ.image (paired k)).card = k := by
  exact ⟨chi_two hk, ⟨⟨0, by omega⟩, side_card _, side_nash hk _⟩, paired_nash k, paired_card k⟩

/-- **No constant factor bounds equilibrium color use on bipartite graphs.**
Given any nonnegative integer $m$, some finite crown graph with chromatic number two has a
proper pure Nash coloring using strictly more than $m$ times its chromatic number of colors.
The palette has one label per vertex. A vertex gets zero in a conflict, and otherwise gets
one point per vertex of its color, itself included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.22, p. 98, asks for a single inefficient
example. The unbounded-factor strengthening for the displayed payoff on p. 89 is proved here. -/
theorem unbounded_color_factor (m : ℕ) : ∃ k : ℕ, (crown k).chromaticNumber = 2 ∧
    (game k).IsNash (paired k) ∧ m * (crown k).chromaticNumber.toNat <
      (univ.image (paired k)).card := by
  let k := 2 * m + 3
  obtain ⟨hc, _, hn, hp⟩ := crown_color_counts (k := k) (by dsimp [k]; omega)
  refine ⟨k, hc, hn, ?_⟩
  rw [hc, hp]; change m * 2 < 2 * m + 3; omega

end MathlibExt.GameTheory.CrownColoring
