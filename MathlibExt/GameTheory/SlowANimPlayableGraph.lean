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

## References

* Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
  Slow$A$-Nim*, INTEGERS 26 (2026), Article G3, pp. 1–25, Theorem 5 (p. 10),
  Corollary 1 (p. 11), and Lemma 3 (p. 12). https://math.colgate.edu/~integers/aag3/aag3.pdf
* This uses `slowANim_isP_iff_of_reduction_eq` in `MathlibExt.GameTheory.SlowANimReductionOutcome`
  and `slowANimReduction_eq_min` in `MathlibExt.GameTheory.SlowANimReductionCap`.
-/

namespace MetaMathlibExt

private theorem reduction_reduced {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    (p : Fin n → ℕ) : SlowANimReduced A (slowANimReduction A p) := by
  classical
  let caps := (Finset.Iic (Finset.univ.sup p)).filter fun m =>
    SlowANimReduced A (fun i => min (p i) m)
  have hne : caps.Nonempty := ⟨0, by simp [caps, slowANimReduced_zero]⟩
  let m := caps.max' hne
  obtain ⟨hm, hred⟩ := Finset.mem_filter.mp (Finset.max'_mem caps hne)
  rw [slowANimReduction_eq_min n A hA p m (Finset.mem_Iic.mp hm) hred]
  · exact hred
  · intro k hk htop hkreduced
    exact (not_le_of_gt hk) (Finset.le_max' caps k
      (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr htop, hkreduced⟩))

private theorem reduction_eq_self {n : ℕ} {A : Finset ℕ} {p : Fin n → ℕ}
    (hp : SlowANimReduced A p) : slowANimReduction A p = p := by
  funext i
  obtain ⟨t, ht, hterm, hzero⟩ := hp i
  let heights := (fun t : Fin n → ℕ => t i) ''
    {t | Relation.ReflTransGen (fun x y => y ∈ slowANimMoves A x) p t ∧ slowANimMoves A t = ∅}
  have hmin := Nat.sInf_le (s := heights) (show 0 ∈ heights from ⟨t, ⟨ht, hterm⟩, hzero⟩)
  change p i - sInf heights = p i
  omega

private theorem isP_iff_reduced {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    (p : Fin n → ℕ) : SlowANimIsP A p ↔ SlowANimIsP A (slowANimReduction A p) :=
  slowANimIsP_iff.trans ((slowANim_isP_iff_of_reduction_eq n A hA p _
    (reduction_eq_self (reduction_reduced hA p)).symm).trans slowANimIsP_iff.symm)

/-- **A kernel for the playable Slow $A$-Nim graph.** For $A \subseteq \{1, \dots, n\}$, the
reduced positions which are P-positions in ordinary Slow $A$-Nim form a set of P-positions
for the playable graph on $n$ stacks: none has an adjusted move to another, and every other
reduced position has an adjusted move to one of them. -/
public theorem slowANimReducedGraph_isPPositionSet (n : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 n) :
    IsPPositionSet (SlowANimReducedGraphMove A)
      {p : {v : Fin n → ℕ // SlowANimReduced A v} | SlowANimIsP A p.1} := by
  classical
  constructor
  · rintro p q hp ⟨v, hv, hq⟩ hqp
    have hP := (SpragueGrundy.isP_iff (slowANimGame n A) p.1).1 (slowANimIsP_iff.mp hp)
    have hred : SlowANimIsP A (slowANimReduction A v) := hq ▸ hqp
    exact hP v hv (slowANimIsP_iff.mp ((isP_iff_reduced hA v).2 hred))
  · intro p hp
    have hnot : ¬ SpragueGrundy.IsP (slowANimGame n A) p.1 := fun h =>
      hp (slowANimIsP_iff.mpr h)
    have hnone := mt (SpragueGrundy.isP_iff (slowANimGame n A) p.1).mpr hnot
    push Not at hnone
    obtain ⟨v, hv, hvp⟩ := hnone
    exact ⟨⟨slowANimReduction A v, reduction_reduced hA v⟩, ⟨v, hv, rfl⟩,
      (isP_iff_reduced hA v).1 (slowANimIsP_iff.mpr hvp)⟩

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
    ⟨slowANimReduction A p, reduction_reduced hA p⟩
  have hwf : WellFounded (fun y x => SlowANimReducedGraphMove A x y) :=
    (measure (fun x : {q : Fin n → ℕ // SlowANimReduced A q} => ∑ i, x.1 i)).wf.mono (by
      rintro y x ⟨v, hv, heq⟩
      change (∑ i, y.1 i) < ∑ i, x.1 i
      rw [heq]
      exact (Finset.sum_le_sum fun i _ => slowANimReduction_le A v i).trans_lt
        (sum_lt_of_mem_slowANimMoves A x.1 v hv))
  have heq := hP.eq hwf (slowANimReducedGraph_isPPositionSet n A hA)
  refine slowANimIsP_iff.symm.trans ((isP_iff_reduced hA p).trans ?_)
  have hr : SlowANimIsP A (slowANimReduction A p) ↔ r ∈ P := by rw [heq]; rfl
  exact hr.trans ⟨fun h => ⟨r, h, rfl⟩, by
    rintro ⟨q, hq, hqr⟩
    have : q = r := Subtype.ext hqr
    exact this ▸ hq⟩

end MetaMathlibExt
