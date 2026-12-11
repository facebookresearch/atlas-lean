/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.Testability.Mixing

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local testability of the left-right Cayley expander code

This file proves `squareCode_testable`, the local testability of the left-right Cayley expander
code of Dinur–Evra–Livne–Lubotzky–Mozes, in the explicit form
`SymmGen.squareCode_testable_of_isExpander`: for `σ > 0`, every finite group `G` with a labelled
symmetric generating family `S` of size `r` whose Cayley graph is a `σ / 4`-expander, every code
`C` that is agreement testable with constant `σ`, and every function `f` on squares,
`min σ 1 / (36 (r + 1)) · dist(f, squareCode C) / #squares ≤ rejectCount C f / |G|`.

## Proof

The proof follows the correction procedure of the paper (Algorithm 4.6). A collection `W` of
`r × r` arrays, one per vertex, has a *disputed* left edge `(x, i)` when row `i` of `W x` differs
from row `invLabel i` of `W (gen i * x)`, and a disputed right edge `(x, j)` when column `j` of
`W x` differs from column `invLabel j` of `W (x * gen j)`; each edge is counted from both endpoints.

1. Start from the local views of `f`, replaced by `0` at rejecting vertices. An edge between two
   accepting vertices is not disputed, so there are at most `4 r` disputed edges per rejecting
   vertex.
2. Instead of iterating the loop of the algorithm, take a collection `W` of tensor codewords
   minimizing twice the number of disputed edges plus the number of vertices where it differs
   from the start. No change at a single vertex decreases its number of disputed edges, and it
   differs from the start at no more than twice the initial number of disputed edges.
3. If `W` has no disputed edge, it is the collection of local views of a codeword `F` of the
   square code (Lemma 3.3 of the paper; a square occurring twice in one local view, at `(i, j)`
   and `(invLabel i, invLabel j)`, gets the same value through two undisputed edges). Then `f`
   differs from `F` on at most `r² (1 + 8 r)` squares per rejecting vertex, and
   `|G| r² = 4 · #squares`.
4. Otherwise, write `a(g)` and `b(g)` for the numbers of disputed left and right edges at `g`.
   Replacing `W g` by the tensor codeword that agreement testability gives for the opinions of
   the left and right neighbors shows
   $\sigma r (a(g) + b(g)) \le \sum_i b(g_i g) + \sum_j a(g g_j)$. Summing against `a + b`, the
   mixing inequality of `Testability/Mixing.lean` and `a + b ≤ (a + b)²` give at least
   `(σ - 2 λ) |G| = σ |G| / 2` disputed edges, so at least `σ |G| / (8 r)` vertices reject.

The fraction of disputed edges in step 4 depends on `r`, which suffices because the statement
lets `κ` depend on `r`; no assumption on the distance of `C` is needed.

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Lemma 3.3, Definition 3.6, Definition 4.3, Theorem 4.5, Algorithm 4.6,
  Lemma 4.7 and Propositions 4.8 and 4.9.
-/

namespace MathlibExt.Combinatorics.GoodLTC

open Finset

section Abstract

variable {V X ι : Type*} [Fintype ι] (D : X → X → ι → Prop) [∀ a b i, Decidable (D a b i)]
  (nbr : V → ι → V)

/-- The number of labels `i` such that the edge `(x, i)` from `x` to `nbr x i` is disputed,
that is, `D (W x) (W (nbr x i)) i` holds. -/
private def disputeCount (W : V → X) (x : V) : ℕ :=
  #{i | D (W x) (W (nbr x i)) i}

/-- The total number of disputed directed edges: `∑ x, disputeCount D nbr W x`. -/
private def totalDisputes [Fintype V] (W : V → X) : ℕ :=
  ∑ x, disputeCount D nbr W x

variable {D nbr} {inv : ι → ι}

omit [Fintype ι] in
/-- For a fixed label `i`, split the number of disputed edges `(x, i)` into the edge at `g`, the
edge ending at `g` (seen from `g` as the edge with label `inv i`), and the rest. -/
private theorem sum_ite_dispute_eq [Fintype V] [DecidableEq V] (hinv : Function.Involutive inv)
    (hnbr : ∀ x i, nbr (nbr x i) (inv i) = x) (hne : ∀ x i, nbr x i ≠ x)
    (hD : ∀ a b i, D a b i ↔ D b a (inv i)) (W : V → X) (g : V) (i : ι) :
    ∑ x, (if D (W x) (W (nbr x i)) i then 1 else 0) =
      (if D (W g) (W (nbr g i)) i then 1 else 0) +
        (if D (W g) (W (nbr g (inv i))) (inv i) then 1 else 0) +
        ∑ x ∈ (univ.erase g).erase (nbr g (inv i)),
          (if D (W x) (W (nbr x i)) i then 1 else 0) := by
  have hy : nbr g (inv i) ∈ univ.erase g := mem_erase.2 ⟨hne _ _, mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ g), ← add_sum_erase _ _ hy, add_assoc]
  congr 2
  have : nbr (nbr g (inv i)) i = g := by simpa [hinv i] using hnbr g (inv i)
  rw [this]
  exact if_congr (hD _ _ _) rfl rfl

/-- **Changing one value.** If `nbr · i` and `nbr · (inv i)` are inverse to each other, `nbr`
has no fixed points and `D a b i ↔ D b a (inv i)`, then replacing `W g` by `w` changes the total
number of disputed edges by twice the change at `g`:
`totalDisputes (update W g w) + 2 * disputeCount W g =
totalDisputes W + 2 * disputeCount (update W g w) g`. -/
private theorem totalDisputes_update [Fintype V] [DecidableEq V] (hinv : Function.Involutive inv)
    (hnbr : ∀ x i, nbr (nbr x i) (inv i) = x) (hne : ∀ x i, nbr x i ≠ x)
    (hD : ∀ a b i, D a b i ↔ D b a (inv i)) (W : V → X) (g : V) (w : X) :
    totalDisputes D nbr (Function.update W g w) + 2 * disputeCount D nbr W g =
      totalDisputes D nbr W + 2 * disputeCount D nbr (Function.update W g w) g := by
  set W' := Function.update W g w
  have key : ∀ U : V → X, totalDisputes D nbr U = 2 * disputeCount D nbr U g +
      ∑ i, ∑ x ∈ (univ.erase g).erase (nbr g (inv i)),
        (if D (U x) (U (nbr x i)) i then 1 else 0) := by
    intro U
    simp only [totalDisputes, disputeCount, card_filter]
    rw [sum_comm]
    simp only [sum_ite_dispute_eq hinv hnbr hne hD U g, sum_add_distrib]
    congr 1
    rw [two_mul]
    congr 1
    exact Equiv.sum_comp hinv.toPerm (fun i => if D (U g) (U (nbr g i)) i then 1 else 0)
  have hrest : ∀ i, ∀ x ∈ (univ.erase g).erase (nbr g (inv i)),
      (if D (W' x) (W' (nbr x i)) i then 1 else 0) =
        (if D (W x) (W (nbr x i)) i then 1 else 0) := by
    intro i x hx
    obtain ⟨hxy, hxg⟩ : x ≠ nbr g (inv i) ∧ x ≠ g := by
      simpa using hx
    have hng : nbr x i ≠ g := by
      rintro h; exact hxy (by rw [← h, hnbr])
    simp [W', Function.update_of_ne hxg, Function.update_of_ne hng]
  rw [key W', key W, sum_congr rfl fun i _ => sum_congr rfl (hrest i)]
  ring

/-- **Disputes near a bad set.** If every `nbr · i` is a bijection and no edge with both
endpoints outside a set `R` is disputed, then there are at most `2 |ι| |R|` disputed edges. -/
private theorem totalDisputes_le [Fintype V] (hbij : ∀ i, Function.Bijective fun x => nbr x i)
    (W : V → X) (R : Finset V) (hR : ∀ x i, x ∉ R → nbr x i ∉ R → ¬ D (W x) (W (nbr x i)) i) :
    totalDisputes D nbr W ≤ 2 * Fintype.card ι * #R := by
  classical
  have hx : ∀ x, disputeCount D nbr W x ≤
      (if x ∈ R then Fintype.card ι else 0) + #{i | nbr x i ∈ R} := by
    intro x
    calc disputeCount D nbr W x
        ≤ ((univ.filter fun _ : ι => x ∈ R) ∪ univ.filter fun i => nbr x i ∈ R).card := by
          refine card_le_card fun i hi => ?_
          simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
          by_contra h
          push Not at h
          exact hR x i h.1 h.2 hi
      _ ≤ (univ.filter fun _ : ι => x ∈ R).card + #{i | nbr x i ∈ R} := card_union_le _ _
      _ = _ := by split_ifs with h <;> simp [h]
  have hsum : ∑ x, #({i | nbr x i ∈ R} : Finset ι) = Fintype.card ι * #R := by
    simp only [card_filter]
    rw [sum_comm]
    have : ∀ i, ∑ x, (if nbr x i ∈ R then 1 else 0) = #R := by
      intro i
      rw [Function.Bijective.sum_comp (hbij i) (fun y => if y ∈ R then 1 else 0)]
      simp
    simp [this]
  calc totalDisputes D nbr W ≤ ∑ x, ((if x ∈ R then Fintype.card ι else 0) +
        #({i | nbr x i ∈ R} : Finset ι)) := sum_le_sum fun x _ => hx x
    _ = Fintype.card ι * #R + Fintype.card ι * #R := by
        rw [sum_add_distrib, hsum, ← sum_filter]
        simp [mul_comm]
    _ = _ := by ring

end Abstract

namespace SymmGen

variable {G : Type*} [Group G] {r : ℕ} (S : SymmGen G r)

/-- The inverse-label map is an involution. -/
private theorem invLabel_involutive : Function.Involutive S.invLabel := S.invLabel_invLabel

/-- The left edge `(x, i)` is disputed between arrays `a` (at `x`) and `b` (at `gen i * x`) when
row `i` of `a` differs from row `invLabel i` of `b`. -/
private def LeftDispute (a b : Fin r → Fin r → ZMod 2) (i : Fin r) : Prop := a i ≠ b (S.invLabel i)

/-- The right edge `(x, j)` is disputed between arrays `a` (at `x`) and `b` (at `x * gen j`) when
column `j` of `a` differs from column `invLabel j` of `b`. -/
private def RightDispute (a b : Fin r → Fin r → ZMod 2) (j : Fin r) : Prop :=
  (fun k => a k j) ≠ fun k => b k (S.invLabel j)

private instance (a b : Fin r → Fin r → ZMod 2) (i : Fin r) : Decidable (S.LeftDispute a b i) :=
  inferInstanceAs (Decidable (¬ _ = _))

private instance (a b : Fin r → Fin r → ZMod 2) (j : Fin r) : Decidable (S.RightDispute a b j) :=
  inferInstanceAs (Decidable (¬ _ = _))

/-- The left neighbor `gen i * x` of `x`. -/
private def leftNbr (x : G) (i : Fin r) : G := S.gen i * x

/-- The right neighbor `x * gen j` of `x`. -/
private def rightNbr (x : G) (j : Fin r) : G := x * S.gen j

private theorem leftDispute_comm (a b : Fin r → Fin r → ZMod 2) (i : Fin r) :
    S.LeftDispute a b i ↔ S.LeftDispute b a (S.invLabel i) := by
  simp [LeftDispute, S.invLabel_invLabel, ne_comm]

private theorem rightDispute_comm (a b : Fin r → Fin r → ZMod 2) (j : Fin r) :
    S.RightDispute a b j ↔ S.RightDispute b a (S.invLabel j) := by
  simp [RightDispute, S.invLabel_invLabel, ne_comm]

private theorem leftNbr_leftNbr (x : G) (i : Fin r) :
    S.leftNbr (S.leftNbr x i) (S.invLabel i) = x := by
  simp [leftNbr, S.gen_invLabel, ← mul_assoc]

private theorem rightNbr_rightNbr (x : G) (j : Fin r) :
    S.rightNbr (S.rightNbr x j) (S.invLabel j) = x := by
  simp [rightNbr, S.gen_invLabel, mul_assoc]

private theorem leftNbr_ne (x : G) (i : Fin r) : S.leftNbr x i ≠ x := by
  simpa [leftNbr] using S.gen_ne_one i

private theorem rightNbr_ne (x : G) (j : Fin r) : S.rightNbr x j ≠ x := by
  simpa [rightNbr] using S.gen_ne_one j

/-- The number of disputed left edges at `x`: labels `i` with row `i` of `W x` different from
row `invLabel i` of `W (gen i * x)`. -/
private def leftCount (W : G → Fin r → Fin r → ZMod 2) (x : G) : ℕ :=
  disputeCount S.LeftDispute S.leftNbr W x

/-- The number of disputed right edges at `x`: labels `j` with column `j` of `W x` different
from column `invLabel j` of `W (x * gen j)`. -/
private def rightCount (W : G → Fin r → Fin r → ZMod 2) (x : G) : ℕ :=
  disputeCount S.RightDispute S.rightNbr W x

section

variable [Fintype G]

/-- The number of disputed directed edges, left and right: each disputed edge is counted from
both of its endpoints. -/
private def disputeTotal (W : G → Fin r → Fin r → ZMod 2) : ℕ :=
  totalDisputes S.LeftDispute S.leftNbr W + totalDisputes S.RightDispute S.rightNbr W

private theorem disputeTotal_eq_sum (W : G → Fin r → Fin r → ZMod 2) :
    S.disputeTotal W = ∑ x, (S.leftCount W x + S.rightCount W x) := by
  simp [disputeTotal, totalDisputes, leftCount, rightCount, sum_add_distrib]

/-- Replacing `W g` by `w` changes the number of disputed directed edges by twice the change of
the number of disputed edges at `g`. -/
private theorem disputeTotal_update [DecidableEq G] (W : G → Fin r → Fin r → ZMod 2) (g : G)
    (w : Fin r → Fin r → ZMod 2) :
    S.disputeTotal (Function.update W g w) + 2 * (S.leftCount W g + S.rightCount W g) =
      S.disputeTotal W + 2 * (S.leftCount (Function.update W g w) g +
        S.rightCount (Function.update W g w) g) := by
  have hL := totalDisputes_update S.invLabel_involutive S.leftNbr_leftNbr S.leftNbr_ne
    S.leftDispute_comm W g w
  have hR := totalDisputes_update S.invLabel_involutive S.rightNbr_rightNbr S.rightNbr_ne
    S.rightDispute_comm W g w
  simp only [disputeTotal, leftCount, rightCount]
  omega

/-- A collection `W` of arrays is *locally optimal* for a code `C` when no collection `W'` of
tensor codewords of `C ⊗ C` that differs from `W` at a single vertex has fewer disputed
edges. -/
private def IsLocallyOptimal (C : Submodule (ZMod 2) (Fin r → ZMod 2))
    (W : G → Fin r → Fin r → ZMod 2) : Prop :=
  ∀ W' : G → Fin r → Fin r → ZMod 2, (∀ g, InTensor C (W' g)) → (∃ g, ∀ x ≠ g, W' x = W x) →
    S.disputeTotal W ≤ S.disputeTotal W'

/-- **Local optimum.** For every collection `W₀` of tensor codewords of `C ⊗ C` there is a
locally optimal collection `W` of tensor codewords with at most as many disputed edges as `W₀`,
differing from `W₀` at no more than twice that many vertices. -/
private theorem exists_locallyOptimal (C : Submodule (ZMod 2) (Fin r → ZMod 2))
    (W0 : G → Fin r → Fin r → ZMod 2) (hW0 : ∀ g, InTensor C (W0 g)) :
    ∃ W : G → Fin r → Fin r → ZMod 2, (∀ g, InTensor C (W g)) ∧ S.IsLocallyOptimal C W ∧
      S.disputeTotal W ≤ S.disputeTotal W0 ∧ #{g | W g ≠ W0 g} ≤ 2 * S.disputeTotal W0 := by
  classical
  obtain ⟨W, hWT, hmin⟩ := (univ.filter fun W : G → Fin r → Fin r → ZMod 2 =>
    ∀ g, InTensor C (W g)).exists_min_image
      (fun W => 2 * S.disputeTotal W + #{g | W g ≠ W0 g}) ⟨W0, by simp [hW0]⟩
  simp only [mem_filter, mem_univ, true_and] at hWT hmin
  have h0 : 2 * S.disputeTotal W + #{g | W g ≠ W0 g} ≤ 2 * S.disputeTotal W0 := by
    simpa using hmin W0 hW0
  refine ⟨W, hWT, fun W' hW' ⟨g, hg⟩ => ?_, by omega, by omega⟩
  have h1 := hmin W' hW'
  have h2 : #{x | W' x ≠ W0 x} ≤ #{x | W x ≠ W0 x} + 1 := by
    calc _ ≤ #(insert g (univ.filter fun x => W x ≠ W0 x)) := card_le_card fun x hx => by
            by_cases hxg : x = g
            · simp [hxg]
            · simp only [mem_insert, mem_filter, mem_univ, true_and] at hx ⊢
              exact Or.inr (by rwa [hg x hxg] at hx)
      _ ≤ _ := card_insert_le _ _
  omega

end

/-- The number of label pairs `(i, j)` at which the opinion of the left neighbor `gen i * g`
(entry `(invLabel i, j)` of its array) differs from that of the right neighbor `g * gen j` (entry
`(i, invLabel j)`) is at most $\sum_i b(g_i g) + \sum_j a(g g_j)$, where `a` and `b` count disputed
left and right edges. -/
private theorem card_neighbor_ne_le (W : G → Fin r → Fin r → ZMod 2) (g : G) :
    #{p : Fin r × Fin r |
        W (S.gen p.1 * g) (S.invLabel p.1) p.2 ≠ W (g * S.gen p.2) p.1 (S.invLabel p.2)} ≤
      ∑ i, S.rightCount W (S.gen i * g) + ∑ j, S.leftCount W (g * S.gen j) := by
  classical
  calc _ ≤ ((univ.filter fun p : Fin r × Fin r =>
          S.RightDispute (W (S.gen p.1 * g)) (W (S.rightNbr (S.gen p.1 * g) p.2)) p.2) ∪
        (univ.filter fun p : Fin r × Fin r =>
          S.LeftDispute (W (g * S.gen p.2)) (W (S.leftNbr (g * S.gen p.2) p.1)) p.1)).card := by
        refine card_le_card fun p hp => ?_
        simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
        by_contra h
        push Not at h
        obtain ⟨h1, h2⟩ := h
        simp only [RightDispute, LeftDispute, rightNbr, leftNbr, not_not] at h1 h2
        exact hp ((congrFun h1 (S.invLabel p.1)).trans
          (by rw [congrFun h2 (S.invLabel p.2), mul_assoc]))
    _ ≤ _ := card_union_le _ _
    _ = _ := by
        congr 1
        · rw [card_filter, Fintype.sum_prod_type]
          simp only [rightCount, disputeCount, card_filter]
        · rw [card_filter, Fintype.sum_prod_type_right]
          simp only [leftCount, disputeCount, card_filter]

section

variable [Fintype G]

/-- **Local structure of disputed edges.** If `C` is agreement testable with constant `σ ≥ 0`
and `W` is a locally optimal collection of tensor codewords, then at every vertex `g`
$\sigma r (a(g) + b(g)) \le \sum_i b(g_i g) + \sum_j a(g g_j)$, where $a$ and $b$ count the
disputed left and right edges. -/
private theorem agreement_disputeCount_le {C : Submodule (ZMod 2) (Fin r → ZMod 2)} {σ : ℝ}
    (hσ : 0 ≤ σ) (hC : AgreementTestable C σ) {W : G → Fin r → Fin r → ZMod 2}
    (hW : ∀ g, InTensor C (W g)) (hopt : S.IsLocallyOptimal C W) (g : G) :
    σ * r * ((S.leftCount W g : ℝ) + S.rightCount W g) ≤
      ∑ i, (S.rightCount W (S.gen i * g) : ℝ) + ∑ j, (S.leftCount W (g * S.gen j) : ℝ) := by
  classical
  set w1 : Fin r → Fin r → ZMod 2 := fun i j => W (S.gen i * g) (S.invLabel i) j with hw1
  set w2 : Fin r → Fin r → ZMod 2 := fun i j => W (g * S.gen j) i (S.invLabel j) with hw2
  obtain ⟨w, hw, hle⟩ := hC w1 w2 (fun i => (hW _).1 _) (fun j => (hW _).2 _)
  have h1 := hopt (Function.update W g w) (fun x => by
    by_cases hx : x = g
    · subst hx; simpa using hw
    · simpa [Function.update_of_ne hx] using hW x) ⟨g, fun x hx => Function.update_of_ne hx _ _⟩
  have h2 := S.disputeTotal_update W g w
  have hloc : S.leftCount W g + S.rightCount W g ≤
      S.leftCount (Function.update W g w) g + S.rightCount (Function.update W g w) g := by
    omega
  have hnL : S.leftCount (Function.update W g w) g = #{i | w1 i ≠ w i} := by
    simp only [leftCount, disputeCount]
    refine congrArg card (filter_congr fun i _ => ?_)
    have hne := S.leftNbr_ne g i
    simp only [leftNbr] at hne
    simp [LeftDispute, leftNbr, Function.update_of_ne hne, w1, ne_comm]
  have hnR : S.rightCount (Function.update W g w) g =
      #{j | (fun i => w2 i j) ≠ fun i => w i j} := by
    simp only [rightCount, disputeCount]
    refine congrArg card (filter_congr fun j _ => ?_)
    have hne := S.rightNbr_ne g j
    simp only [rightNbr] at hne
    simp [RightDispute, rightNbr, Function.update_of_ne hne, w2, ne_comm]
  have hcard := S.card_neighbor_ne_le W g
  have hloc' : ((S.leftCount W g : ℝ) + S.rightCount W g) ≤
      (#{i | w1 i ≠ w i} : ℝ) + #{j | (fun i => w2 i j) ≠ fun i => w i j} := by
    rw [← hnL, ← hnR]; exact_mod_cast hloc
  calc σ * r * ((S.leftCount W g : ℝ) + S.rightCount W g)
      ≤ σ * r * ((#{i | w1 i ≠ w i} : ℝ) + #{j | (fun i => w2 i j) ≠ fun i => w i j}) := by
        gcongr
    _ ≤ #{p : Fin r × Fin r | w1 p.1 p.2 ≠ w2 p.1 p.2} := by convert hle
    _ ≤ _ := by exact_mod_cast hcard

/-- **Many disputed edges.** If `C` is agreement testable with constant `σ ≥ 0`, the Cayley
graph of `S` is a `λ`-expander with `λ > 0`, and `W` is a locally optimal collection of tensor
codewords with at least one disputed edge, then it has at least $(\sigma - 2\lambda) |G|$
disputed directed edges. -/
private theorem disputeTotal_ge {C : Submodule (ZMod 2) (Fin r → ZMod 2)} {σ lam : ℝ} (hσ : 0 ≤ σ)
    (hC : AgreementTestable C σ) (hS : S.IsExpander lam) (hlam : 0 < lam)
    {W : G → Fin r → Fin r → ZMod 2} (hW : ∀ g, InTensor C (W g))
    (hopt : S.IsLocallyOptimal C W) (hpos : 0 < S.disputeTotal W) :
    (σ - 2 * lam) * Fintype.card G ≤ S.disputeTotal W := by
  have hr : 0 < r := by
    refine Nat.pos_of_ne_zero fun hr => ?_
    subst hr
    simp [disputeTotal_eq_sum, leftCount, rightCount, disputeCount] at hpos
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set a : G → ℝ := fun x => (S.leftCount W x : ℝ) with ha
  set b : G → ℝ := fun x => (S.rightCount W x : ℝ) with hb
  set s : G → ℝ := fun x => a x + b x with hs
  have ha0 : ∀ x, 0 ≤ a x := fun x => Nat.cast_nonneg _
  have hb0 : ∀ x, 0 ≤ b x := fun x => Nat.cast_nonneg _
  have hD : (S.disputeTotal W : ℝ) = ∑ x, s x := by
    rw [disputeTotal_eq_sum]; push_cast; rfl
  have hsum : ∑ x, s x = ∑ x, a x + ∑ x, b x := sum_add_distrib
  have hloc : ∀ g, s g * (σ * r * s g) ≤
      s g * ∑ i, b (S.gen i * g) + s g * ∑ j, a (g * S.gen j) := by
    intro g
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (S.agreement_disputeCount_le hσ hC hW hopt g)
      (add_nonneg (ha0 g) (hb0 g))
  have hmixL := hS.sum_mul_sum_gen_mul_le_add hlam hr s b
  have hmixR := hS.sum_mul_sum_mul_gen_le_add hlam hr s a
  have hasq : ∑ x, a x ^ 2 ≤ ∑ x, s x ^ 2 :=
    sum_le_sum fun x _ => pow_le_pow_left₀ (ha0 x) (by simp [s, hb0 x]) 2
  have hbsq : ∑ x, b x ^ 2 ≤ ∑ x, s x ^ 2 :=
    sum_le_sum fun x _ => pow_le_pow_left₀ (hb0 x) (by simp [s, ha0 x]) 2
  have hlin : ∑ x, s x ≤ ∑ x, s x ^ 2 := by
    refine sum_le_sum fun x _ => ?_
    have : (S.leftCount W x + S.rightCount W x : ℕ) ≤
        (S.leftCount W x + S.rightCount W x) ^ 2 := Nat.le_self_pow two_ne_zero _
    simpa [s, a, b] using
      (by exact_mod_cast this : ((S.leftCount W x + S.rightCount W x : ℕ) : ℝ) ≤ _)
  have hlamr : 0 ≤ lam * r := by positivity
  have hb' : lam * r * (∑ x, b x ^ 2) ≤ lam * r * (∑ x, s x ^ 2) :=
    mul_le_mul_of_nonneg_left hbsq hlamr
  have ha' : lam * r * (∑ x, a x ^ 2) ≤ lam * r * (∑ x, s x ^ 2) :=
    mul_le_mul_of_nonneg_left hasq hlamr
  have hmain : σ * r * (∑ x, s x ^ 2) ≤
      r * (∑ x, s x) ^ 2 / Fintype.card G + 2 * lam * r * (∑ x, s x ^ 2) := by
    have h1 : σ * r * (∑ x, s x ^ 2) ≤
        ∑ g, s g * ∑ i, b (S.gen i * g) + ∑ g, s g * ∑ j, a (g * S.gen j) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun g _ => ?_
      have := hloc g
      nlinarith
    have h2 : r * (∑ x, s x) * (∑ x, b x) / Fintype.card G +
        r * (∑ x, s x) * (∑ x, a x) / Fintype.card G =
          r * (∑ x, s x) ^ 2 / Fintype.card G := by
      rw [← add_div, hsum]; ring
    linarith
  rw [hD]
  set D := ∑ x, s x with hDdef
  set Q := ∑ x, s x ^ 2 with hQdef
  have hD0 : 0 ≤ D := sum_nonneg fun x _ => add_nonneg (ha0 x) (hb0 x)
  rcases le_or_gt (σ - 2 * lam) 0 with h | h
  · nlinarith
  · have hDpos : 0 < D := by rw [← hD]; exact_mod_cast hpos
    have h3 : (σ - 2 * lam) * Q ≤ D ^ 2 / Fintype.card G := by
      have e1 : (r : ℝ) * ((σ - 2 * lam) * Q) = σ * r * Q - 2 * lam * r * Q := by ring
      have e2 : (r : ℝ) * (D ^ 2 / Fintype.card G) = r * D ^ 2 / Fintype.card G := by ring
      have h' : r * ((σ - 2 * lam) * Q) ≤ r * (D ^ 2 / Fintype.card G) := by linarith
      exact le_of_mul_le_mul_left h' hr'
    rw [le_div_iff₀ hn] at h3
    have h4 : (σ - 2 * lam) * Fintype.card G * D ≤ D * D := by
      have : (σ - 2 * lam) * D ≤ (σ - 2 * lam) * Q := mul_le_mul_of_nonneg_left hlin h.le
      nlinarith
    exact le_of_mul_le_mul_right h4 hDpos

end

/-- The zero array lies in every tensor code. -/
private theorem inTensor_zero (C : Submodule (ZMod 2) (Fin r → ZMod 2)) : InTensor C 0 :=
  ⟨fun _ => C.zero_mem, fun _ => C.zero_mem⟩

open Classical in
/-- The initial collection of local views: the local view of `f` at `g` if it lies in `C ⊗ C`,
and `0` otherwise. -/
private noncomputable def initView (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (f : S.Square → ZMod 2)
    (g : G) : Fin r → Fin r → ZMod 2 :=
  if InTensor C (S.localView f g) then S.localView f g else 0

private theorem initView_inTensor (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (f : S.Square → ZMod 2)
    (g : G) : InTensor C (S.initView C f g) := by
  unfold initView
  split_ifs with h
  · exact h
  · exact inTensor_zero C

private theorem initView_of_inTensor {C : Submodule (ZMod 2) (Fin r → ZMod 2)}
    {f : S.Square → ZMod 2}
    {g : G} (h : InTensor C (S.localView f g)) : S.initView C f g = S.localView f g := by
  simp [initView, h]

section

variable [Fintype G]

open Classical in
/-- The vertices at which the vertex test rejects `f`. -/
private noncomputable def rejSet (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (f : S.Square → ZMod 2) :
    Finset G :=
  univ.filter fun g => ¬ InTensor C (S.localView f g)

private theorem card_rejSet (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (f : S.Square → ZMod 2) :
    #(S.rejSet C f) = S.rejectCount C f := rfl

private theorem not_mem_rejSet {C : Submodule (ZMod 2) (Fin r → ZMod 2)} {f : S.Square → ZMod 2}
    {g : G} : g ∉ S.rejSet C f ↔ InTensor C (S.localView f g) := by
  simp [rejSet]

/-- The initial collection of local views has at most `4 r` disputed directed edges per
rejecting vertex. -/
private theorem disputeTotal_initView_le (C : Submodule (ZMod 2) (Fin r → ZMod 2))
    (f : S.Square → ZMod 2) :
    S.disputeTotal (S.initView C f) ≤ 4 * r * S.rejectCount C f := by
  have hL := totalDisputes_le (D := S.LeftDispute) (nbr := S.leftNbr)
    (fun i => by simpa [leftNbr] using (Equiv.mulLeft (S.gen i)).bijective) (S.initView C f)
    (S.rejSet C f) (by
      intro x i hx hy
      rw [not_mem_rejSet] at hx hy
      simp only [leftNbr] at hy
      simp only [LeftDispute, leftNbr, not_not, S.initView_of_inTensor hx,
        S.initView_of_inTensor hy]
      funext j
      simp [localView])
  have hR := totalDisputes_le (D := S.RightDispute) (nbr := S.rightNbr)
    (fun j => by simpa [rightNbr] using (Equiv.mulRight (S.gen j)).bijective) (S.initView C f)
    (S.rejSet C f) (by
      intro x j hx hy
      rw [not_mem_rejSet] at hx hy
      simp only [rightNbr] at hy
      simp only [RightDispute, rightNbr, not_not, S.initView_of_inTensor hx,
        S.initView_of_inTensor hy]
      funext i
      simp [localView])
  simp only [Fintype.card_fin, card_rejSet] at hL hR
  rw [disputeTotal]
  linarith

/-- **Gluing consistent local views.** If `W` assigns a tensor codeword of `C ⊗ C` to every
vertex and has no disputed edge, there is a codeword `F` of the square code whose local view at
every vertex `g` is `W g`. -/
private theorem exists_mem_squareCode_of_disputeTotal_eq_zero
    {C : Submodule (ZMod 2) (Fin r → ZMod 2)}
    {W : G → Fin r → Fin r → ZMod 2} (hW : ∀ g, InTensor C (W g)) (h0 : S.disputeTotal W = 0) :
    ∃ F ∈ S.squareCode C, ∀ g i j, F (S.mkSquare g i j) = W g i j := by
  have h0' := h0
  simp only [disputeTotal_eq_sum, sum_eq_zero_iff, mem_univ, true_implies, Nat.add_eq_zero_iff,
    leftCount, rightCount, disputeCount, card_eq_zero, filter_eq_empty_iff] at h0'
  have hL : ∀ g i j, W g i j = W (S.gen i * g) (S.invLabel i) j := fun g i j => by
    have : ¬ S.LeftDispute (W g) (W (S.leftNbr g i)) i := fun h => (h0' g).1 h
    exact congrFun (not_not.1 this) j
  have hR : ∀ g i j, W g i j = W (g * S.gen j) i (S.invLabel j) := fun g i j => by
    have : ¬ S.RightDispute (W g) (W (S.rightNbr g j)) j := fun h => (h0' g).2 h
    exact congrFun (not_not.1 this) i
  let F : S.Square → ZMod 2 := Quotient.lift (fun s => W s.1 s.2.1 s.2.2) (by
    rintro ⟨g, i, j⟩ t (rfl | rfl | rfl | rfl)
    · rfl
    · exact hL g i j
    · exact hR g i j
    · exact (hR g i j).trans (hL _ _ _))
  have hF : ∀ g i j, F (S.mkSquare g i j) = W g i j := fun _ _ _ => rfl
  refine ⟨F, fun g => ?_, hF⟩
  have : S.localView F g = W g := funext fun i => funext fun j => hF g i j
  rw [this]
  exact hW g

/-- If the local view of `F` at every vertex `g` is `W g`, then `f` and `F` differ on at most
`r²` times the number of vertices `g` with `W g` different from the local view of `f` at `g`. -/
private theorem hammingNorm_sub_le (f F : S.Square → ZMod 2) (W : G → Fin r → Fin r → ZMod 2)
    (hF : ∀ g i j, F (S.mkSquare g i j) = W g i j) :
    hammingNorm (f - F) ≤ #{g | W g ≠ S.localView f g} * r * r := by
  classical
  calc hammingNorm (f - F)
      ≤ #(((univ.filter fun g => W g ≠ S.localView f g) ×ˢ
          (univ : Finset (Fin r × Fin r))).image fun p => S.mkSquare p.1 p.2.1 p.2.2) := by
        refine card_le_card fun s hs => ?_
        simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, sub_ne_zero] at hs
        obtain ⟨⟨g, i, j⟩, rfl⟩ := Quotient.exists_rep s
        refine mem_image.2 ⟨(g, i, j), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun h => hs ?_⟩,
          mem_univ _⟩, rfl⟩
        change f (S.mkSquare g i j) = F (S.mkSquare g i j)
        rw [hF, h]
        rfl
    _ ≤ _ := card_image_le
    _ = _ := by simp [card_product, mul_assoc]

end

end SymmGen

/-- **Local testability with explicit constants.** Let `σ > 0`, let `S` be a labelled symmetric
generating family of size `r` of a finite group `G` whose Cayley graph is a `σ / 4`-expander, and
let `C` be agreement testable with constant `σ`. Then for every `f` on squares,
`min σ 1 / (36 (r + 1)) · dist(f, squareCode C) / #squares ≤ rejectCount C f / |G|`. -/
theorem SymmGen.squareCode_testable_of_isExpander {G : Type*} [Group G] [Fintype G] {r : ℕ}
    (S : SymmGen G r) {σ : ℝ} (hσ : 0 < σ) (hS : S.IsExpander (σ / 4))
    {C : Submodule (ZMod 2) (Fin r → ZMod 2)} (hC : AgreementTestable C σ)
    (f : S.Square → ZMod 2) :
    min σ 1 / (36 * ((r : ℝ) + 1)) *
        ((S.distToCode (S.squareCode C) f : ℝ) / Fintype.card S.Square) ≤
      (S.rejectCount C f : ℝ) / Fintype.card G := by
  classical
  set κ := min σ 1 / (36 * ((r : ℝ) + 1)) with hκ
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / (36 * ((r : ℝ) + 1)) := by rw [hκ]; gcongr; exact min_le_right _ _
  have hκσ : κ ≤ σ / (36 * ((r : ℝ) + 1)) := by rw [hκ]; gcongr; exact min_le_left _ _
  obtain ⟨W, hW, hopt, hΔ, hcnt⟩ :=
    S.exists_locallyOptimal C (S.initView C f) (S.initView_inTensor C f)
  have hW0 := S.disputeTotal_initView_le C f
  have hsq := S.card_mul_sq_eq_four_mul_card_square
  have hdist_le : ∀ c ∈ S.squareCode C,
      S.distToCode (S.squareCode C) f ≤ hammingNorm (f - c) :=
    fun c hc => Nat.sInf_le ⟨c, hc, rfl⟩
  rcases (Fintype.card S.Square).eq_zero_or_pos with hN | hN
  · rw [hN, Nat.cast_zero, div_zero, mul_zero]; positivity
  have hN' : (0 : ℝ) < Fintype.card S.Square := by exact_mod_cast hN
  rw [mul_div_assoc', div_le_div_iff₀ hN' hn]
  rcases (S.disputeTotal W).eq_zero_or_pos with h0 | hpos
  · -- no disputed edge: `W` glues to a codeword close to `f`
    obtain ⟨F, hF, hFW⟩ := S.exists_mem_squareCode_of_disputeTotal_eq_zero hW h0
    have hd := (hdist_le F hF).trans (S.hammingNorm_sub_le f F W hFW)
    have hV : #{g | W g ≠ S.localView f g} ≤
        #{g | W g ≠ S.initView C f g} + S.rejectCount C f := by
      calc _ ≤ #((univ.filter fun g => W g ≠ S.initView C f g) ∪ S.rejSet C f) :=
            card_le_card fun g hg => by
              simp only [mem_filter, mem_univ, true_and, mem_union] at hg ⊢
              by_contra h
              push Not at h
              obtain ⟨h1, h2⟩ := h
              rw [SymmGen.not_mem_rejSet] at h2
              exact hg (by rw [h1, S.initView_of_inTensor h2])
        _ ≤ _ := card_union_le _ _
    have hd' : (S.distToCode (S.squareCode C) f : ℝ) ≤
        (r : ℝ) * r * (1 + 8 * r) * S.rejectCount C f := by
      have : S.distToCode (S.squareCode C) f ≤ (1 + 8 * r) * S.rejectCount C f * r * r := by
        refine hd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
        nlinarith
      calc (S.distToCode (S.squareCode C) f : ℝ)
          ≤ (((1 + 8 * r) * S.rejectCount C f * r * r : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
    have hsq' : (Fintype.card G : ℝ) * (r * r) ≤ 4 * Fintype.card S.Square := by
      rw [← sq]; exact_mod_cast hsq.le
    have hκ8 : κ * (1 + 8 * r) ≤ 1 / 4 := by
      calc κ * (1 + 8 * r) ≤ 1 / (36 * ((r : ℝ) + 1)) * (1 + 8 * r) := by gcongr
        _ ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
    have hrej : (0 : ℝ) ≤ S.rejectCount C f := Nat.cast_nonneg _
    calc κ * (S.distToCode (S.squareCode C) f) * Fintype.card G
        ≤ κ * ((r : ℝ) * r * (1 + 8 * r) * S.rejectCount C f) * Fintype.card G := by gcongr
      _ = (κ * (1 + 8 * r)) * (S.rejectCount C f * (Fintype.card G * (r * r))) := by ring
      _ ≤ 1 / 4 * (S.rejectCount C f * (4 * Fintype.card S.Square)) := by gcongr
      _ = _ := by ring
  · -- some disputed edge: many vertices reject
    have hge := S.disputeTotal_ge hσ.le hC hS (by positivity) hW hopt hpos
    have hΔ' : (S.disputeTotal W : ℝ) ≤ 4 * r * S.rejectCount C f := by
      exact_mod_cast hΔ.trans hW0
    have hd : (S.distToCode (S.squareCode C) f : ℝ) ≤ Fintype.card S.Square := by
      have := (hdist_le 0 (S.squareCode C).zero_mem).trans
        (hammingNorm_le_card_fintype (x := f - 0))
      exact_mod_cast this
    have hκn : κ * Fintype.card G ≤ S.rejectCount C f := by
      have h1 : σ * Fintype.card G ≤ 8 * r * S.rejectCount C f := by nlinarith
      calc κ * Fintype.card G ≤ σ / (36 * ((r : ℝ) + 1)) * Fintype.card G := by gcongr
        _ = σ * Fintype.card G / (36 * ((r : ℝ) + 1)) := by ring
        _ ≤ 8 * r * S.rejectCount C f / (36 * ((r : ℝ) + 1)) := by gcongr
        _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          have : (0 : ℝ) ≤ S.rejectCount C f := Nat.cast_nonneg _
          nlinarith
    calc κ * (S.distToCode (S.squareCode C) f) * Fintype.card G
        ≤ κ * Fintype.card S.Square * Fintype.card G := by gcongr
      _ = κ * Fintype.card G * Fintype.card S.Square := by ring
      _ ≤ _ := by gcongr

/-- **Local testability of the left-right Cayley expander code.** For `σ₁ > 0` there is `λ₀ > 0`
(the proof takes `λ₀ = σ₁ / 4`) such that for every `r` there is `κ > 0` (the proof takes
`κ = min σ₁ 1 / (36 (r + 1))`) with the following property. For every finite group `G` with a
labelled symmetric generating family of size `r` whose Cayley graph is a `λ₀`-expander, every code
`C` of length `r` with `AgreementTestable C σ₁` (agreement testability `σ(C) ≥ 2 σ₁` in the
source's normalization), and every function `f` on squares, the fraction of vertices whose local
view of `f` is not in `C ⊗ C` is at least `κ` times the relative distance from `f` to the square
code.

This is a form of Theorem 4.5 of arXiv:2207.11929 for the vertex tester of Definition 4.3, for the
complex `Cay²(A; G; A)` with the same family on both sides, generators allowed to repeat and no
total no-conjugacy condition. The expansion hypothesis is two-sided (`SymmGen.IsExpander`),
whereas the source bounds only the second largest eigenvalue; the proof uses this in the mixing
inequality of `Testability/Mixing.lean`. The source assumes `λ` small in terms of both the relative
distance and the agreement testability of `C`; here `λ₀` depends only on `σ₁`, which is
`σ(C) / 8` in the source's units when `σ(C) = 2 σ₁`, and no assumption on the distance of `C` is
made. The constants differ from the source's; as there, `κ` depends on `r` but not on the
group. -/
theorem squareCode_testable :
    ∀ σ₁ : ℝ, 0 < σ₁ → ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ r : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ (G : Type) [Group G] [Fintype G] (S : SymmGen G r), S.IsExpander lam₀ →
      ∀ C : Submodule (ZMod 2) (Fin r → ZMod 2), AgreementTestable C σ₁ →
      ∀ f : S.Square → ZMod 2,
        κ * ((S.distToCode (S.squareCode C) f : ℝ) / Fintype.card S.Square) ≤
          (S.rejectCount C f : ℝ) / Fintype.card G := fun σ₁ hσ₁ =>
  ⟨σ₁ / 4, by positivity, fun r => ⟨min σ₁ 1 / (36 * ((r : ℝ) + 1)), by positivity,
    fun _ _ _ S hS _ hC f => S.squareCode_testable_of_isExpander hσ₁ hS hC f⟩⟩

end MathlibExt.Combinatorics.GoodLTC

end
