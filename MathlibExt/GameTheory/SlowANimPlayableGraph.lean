/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SlowANim
import MathlibExt.GameTheory.SlowANimReductionCap
import MathlibExt.GameTheory.SlowANimReductionOutcome

/-!
# P-positions of the playable Slow A-Nim graph

For Slow $A$-Nim on $n$ labelled stacks with $A \subseteq \{1, \dots, n\}$, passing to the
reduction preserves the outcome. On the subtype of reduced positions, the ordinary losing
positions form a set of P-positions for the adjusted moves, and the token count gives uniqueness.
The proofs use `slowANim_isP_iff_reduction` from `MathlibExt.GameTheory.SlowANimReductionOutcome`
and `slowANimReduction_eq_min` from `MathlibExt.GameTheory.SlowANimReductionCap`.

For $A, B \subseteq \{1, \dots, n\}$ with the same reduced positions, every position has the same
reduction in both games (`slowANimReduction_eq_of_reduced_iff`), as Lemma 3 computes the reduction
from the reduced positions alone.

Supporting lemmas: for $A \subseteq \{1, \dots, n\}$, the reduction of every position is reduced
(`slowANimReduced_slowANimReduction`); for every finite set $A$, a reduced position is its own
reduction (`slowANimReduction_eq_self_of_reduced`), and every move of the playable graph lowers
the total number of tokens, so the graph has no infinite play
(`slowANimReducedGraphMove_wellFounded`).

## References

* Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
  Slow$A$-Nim*, INTEGERS 26 (2026), Article G3, pp. 1–25, Theorem 5 (p. 10),
  Corollary 1 (p. 11), and Lemma 3 (p. 12). https://math.colgate.edu/~integers/aag3/aag3.pdf
-/

namespace MetaMathlibExt

-- Among the heights `m ≤ max p` whose chop `ctt(p, m)` is reduced, such as `0`, the largest, with
-- what Lemma 3 (`slowANimReduction_eq_min`) asks of it, for every finite set `A`.
private theorem exists_largest_reduced_cap {n : ℕ} (A : Finset ℕ) (p : Fin n → ℕ) :
    ∃ m ≤ Finset.univ.sup p, (SlowANimReduced A fun i => min (p i) m) ∧
      ∀ m', m < m' → m' ≤ Finset.univ.sup p → ¬ SlowANimReduced A fun i => min (p i) m' := by
  classical
  let caps := (Finset.Iic (Finset.univ.sup p)).filter fun m =>
    SlowANimReduced A (fun i => min (p i) m)
  have hne : caps.Nonempty := ⟨0, by simp [caps, slowANimReduced_zero]⟩
  obtain ⟨hm, hred⟩ := Finset.mem_filter.mp (Finset.max'_mem caps hne)
  exact ⟨caps.max' hne, Finset.mem_Iic.mp hm, hred, fun k hk htop hkred => (not_le_of_gt hk)
    (Finset.le_max' caps k (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr htop, hkred⟩))⟩

-- For `A ⊆ {1, …, n}`, the reduction of every position is reduced: by
-- `slowANimReduction_eq_min`, it chops the position at the largest height whose chop is reduced.
public theorem slowANimReduced_slowANimReduction {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) (p : Fin n → ℕ) : SlowANimReduced A (slowANimReduction A p) := by
  obtain ⟨m, hm, hred, hmax⟩ := exists_largest_reduced_cap A p
  rw [slowANimReduction_eq_min n A hA p m hm hred hmax]
  exact hred

/-- **Slow A-Nim reductions depend only on the reduced positions.** Let $A$ and $B$ be subsets of
$\{1, \dots, n\}$ such that a position of Slow $A$-Nim on $n$ stacks is reduced if and only if it
is reduced in Slow $B$-Nim. Then every position on $n$ stacks has the same reduction in Slow
$A$-Nim as in Slow $B$-Nim.

Source: derived here from Lemma 3 of Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of
Some Infinite Families of Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, by which the reduction of
a position chops it at the largest height whose chop is reduced. -/
public theorem slowANimReduction_eq_of_reduced_iff {n : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) (hB : B ⊆ Finset.Icc 1 n)
    (h : ∀ p : Fin n → ℕ, SlowANimReduced A p ↔ SlowANimReduced B p) (p : Fin n → ℕ) :
    slowANimReduction A p = slowANimReduction B p := by
  obtain ⟨m, hm, hred, hmax⟩ := exists_largest_reduced_cap A p
  rw [slowANimReduction_eq_min n A hA p m hm hred hmax,
    slowANimReduction_eq_min n B hB p m hm ((h _).mp hred) fun k hk htop =>
      (h _).not.mp (hmax k hk htop)]

-- A reduced position is its own reduction: every stack can be emptied by some play.
public theorem slowANimReduction_eq_self_of_reduced {n : ℕ} {A : Finset ℕ} {p : Fin n → ℕ}
    (hp : SlowANimReduced A p) : slowANimReduction A p = p := by
  funext i
  obtain ⟨t, hpt, -, hti⟩ := hp i
  have hreserve := sub_slowANimReduction_le_of_reflTransGen hpt i
  have hle := slowANimReduction_le A p i
  omega

-- Every move of the playable graph lowers the total number of tokens, so no play is infinite.
public theorem slowANimReducedGraphMove_wellFounded {n : ℕ} (A : Finset ℕ) :
    WellFounded fun y x : {p : Fin n → ℕ // SlowANimReduced A p} =>
      SlowANimReducedGraphMove A x y :=
  (measure fun x : {p : Fin n → ℕ // SlowANimReduced A p} => ∑ i, x.1 i).wf.mono (by
    rintro y x ⟨v, hv, heq⟩
    change (∑ i, y.1 i) < ∑ i, x.1 i
    rw [heq]
    exact (Finset.sum_le_sum fun i _ => slowANimReduction_le A v i).trans_lt
      (sum_lt_of_mem_slowANimMoves A x.1 v hv))

/-- **A kernel for the playable Slow $A$-Nim graph.** For $A \subseteq \{1, \dots, n\}$, the
reduced positions which are P-positions in ordinary Slow $A$-Nim form a set of P-positions
for the playable graph on $n$ stacks: none has an adjusted move to another, and every other
reduced position has an adjusted move to one of them.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Section 3.3: Theorem 5 (p. 10) and Corollary 1
(p. 11), with the reduction computed by Lemma 3 (p. 12). -/
public theorem slowANimReducedGraph_isPPositionSet (n : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 n) :
    IsPPositionSet (SlowANimReducedGraphMove A)
      {p : {v : Fin n → ℕ // SlowANimReduced A v} | SlowANimIsP A p.1} := by
  classical
  constructor
  · rintro p q hp ⟨v, hv, hq⟩ hqp
    have hP := (SpragueGrundy.isP_iff (slowANimGame n A) p.1).1 (slowANimIsP_iff.mp hp)
    have hred : SlowANimIsP A (slowANimReduction A v) := hq ▸ hqp
    exact hP v hv ((slowANim_isP_iff_reduction A v).mpr (slowANimIsP_iff.mp hred))
  · intro p hp
    have hnot : ¬ SpragueGrundy.IsP (slowANimGame n A) p.1 := fun h =>
      hp (slowANimIsP_iff.mpr h)
    have hnone := mt (SpragueGrundy.isP_iff (slowANimGame n A) p.1).mpr hnot
    push Not at hnone
    obtain ⟨v, hv, hvp⟩ := hnone
    exact ⟨⟨slowANimReduction A v, slowANimReduced_slowANimReduction hA v⟩,
      ⟨v, hv, rfl⟩,
      slowANimIsP_iff.mpr ((slowANim_isP_iff_reduction A v).mp hvp)⟩

/-- **P-positions of Slow $A$-Nim via the playable game graph.** Let $n \in \mathbb{N}$ and
$A \subseteq \{1, \dots, n\}$. Let $\tilde P$ be a set of P-positions for the moves of the
playable game graph of Slow$A$-Nim $\mathrm{SN}(n, A)$, whose positions are the reduced
positions: no position in $\tilde P$ has a move to a position in $\tilde P$, and every reduced
position outside $\tilde P$ has a move to a position in $\tilde P$. Then a position $p$ of
$\mathrm{SN}(n, A)$ is a P-position if and only if its reduction $r(p)$ lies in $\tilde P$.

This combines the source's two statements, one for P-positions and one for N-positions.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 5. -/
public theorem slowANim_isP_iff_reduction_mem (n : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 n) {P : Set {p : Fin n → ℕ // SlowANimReduced A p}}
    (hP : IsPPositionSet (SlowANimReducedGraphMove A) P) (p : Fin n → ℕ) :
    SpragueGrundy.IsP (slowANimGame n A) p ↔ ∃ q ∈ P, q.1 = slowANimReduction A p := by
  let r : {q : Fin n → ℕ // SlowANimReduced A q} :=
    ⟨slowANimReduction A p, slowANimReduced_slowANimReduction hA p⟩
  have heq := hP.eq (slowANimReducedGraphMove_wellFounded A)
    (slowANimReducedGraph_isPPositionSet n A hA)
  refine (slowANim_isP_iff_reduction A p).trans (slowANimIsP_iff.symm.trans ?_)
  have hr : SlowANimIsP A (slowANimReduction A p) ↔ r ∈ P := by rw [heq]; rfl
  exact hr.trans ⟨fun h => ⟨r, h, rfl⟩, by
    rintro ⟨q, hq, hqr⟩
    have : q = r := Subtype.ext hqr
    exact this ▸ hq⟩

end MetaMathlibExt
