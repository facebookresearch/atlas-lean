/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Parameterized.PermutationConsensus
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
public import WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

/-!
# Complexity of median and closest permutations

Cunha, Sau and Souza, *On the complexity of the median and closest permutation problems*,
arXiv:2311.17224 v1, Sections 2–4, Appendices A–B and Table 1 (published as
doi:10.1186/s13015-024-00269-z). The source's results cover its four move metrics and its
breakpoint distance; the `.breakpoint` metric here is a different count (see `breakpoints`),
so for it the kernel statements below are not the source's. MEDIAN sums distances and
CLOSEST takes their maximum. Fixing the number of input rows is different from
parameterizing by the objective bound. Here `d` in a threshold decision is an input,
not a supplied certificate of the unknown optimum. The optimum is the least feasible
threshold; `IsOptimal` compares a candidate with every permutation, including candidates
that are not input rows. A decision kernel preserves the answer at the supplied threshold:
`OPT(rows) ≤ d` if and only if `OPT(rows') ≤ d'` for its output `(rows', d')` on valid
input. This does not require equal optimum values, a way to recover an optimal center,
or an output-size bound in the unknown optimum when `d` is larger.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)

/-- The fixed slice of BLOCK-INTERCHANGE MEDIAN at three inputs belongs to NP. -/
public theorem_wanted blockMedianThree_mem_NP :
    language (.moves .blockInterchange) .median (some 3) ∈ NP

/-- SAT reduces to BLOCK-INTERCHANGE MEDIAN already on its three-input slice. Together
with membership this is NP-completeness, and a fixed NP-hard slice witnesses para-NP-hardness
with the number of inputs as parameter. -/
public theorem_wanted sat_to_blockMedianThree :
    PolyManyOneRed Cslib.CookLevin.satDec (language (.moves .blockInterchange) .median (some 3))

/-- Block-interchange distance to the identity adds across a separated union. In
sublevel-set notation a budget is feasible precisely when it can be split between the
components. This does not require an optimal path to respect the separator at every step. -/
public theorem_wanted blockUnion_toIdentity (a b : List ℕ)
    (ha : a.Perm (List.range' 1 a.length)) (hb : b.Perm (List.range' 1 b.length)) (t : ℕ) :
    within (.moves .blockInterchange) (separatedUnion a b)
        (List.range' 1 (a.length + b.length + 1)) t = true ↔
      ∃ u ≤ t, within (.moves .blockInterchange) a (List.range' 1 a.length) u = true ∧
        within (.moves .blockInterchange) b (List.range' 1 b.length) (t - u) = true

/-- A median of the three inputs, repeated six times, is a closest permutation of the
three constructed rows, and conversely. Optimality on the right is among *all*
permutations of the enlarged alphabet, not just separated unions. -/
public theorem_wanted median_iff_six_closest (a b c s : List ℕ)
    (hrows : wellFormed [a, b, c] = true) (hs : s.Perm (List.range' 1 a.length)) :
    IsOptimal (.moves .blockInterchange) .median s [a, b, c] ↔
      IsOptimal (.moves .blockInterchange) .closest (six s s s s s s) (closestTriple a b c)

/-- The explicit six-component construction is a polynomial-time reduction on the
entire binary language, including no-instances. Each of the three rows contains each
original twice, so the sum threshold `t` becomes the radius `2*t`. Together with
`sat_to_blockMedianThree`, the three-input slice of BLOCK-INTERCHANGE CLOSEST is NP-hard. -/
public theorem_wanted tripleMap_reduces :
    IsPolyTime tripleMap ∧ ∀ w,
      language (.moves .blockInterchange) .median (some 3) w =
        language (.moves .blockInterchange) .closest (some 3) (tripleMap w)

/-- SHORT-BLOCK-MOVE CLOSEST is NP-hard when the number of rows is part of the input. -/
public theorem_wanted sat_to_shortBlockClosest :
    PolyManyOneRed Cslib.CookLevin.satDec (language (.moves .shortBlock) .closest none)

/-- A polynomial decision kernel maps the input in polynomial time to a valid instance
of the same problem with the same yes/no answer. Both its entire binary size and its
new numerical budget are polynomial in the original budget. A nondecoding word has
parameter zero. The map has no access to a solution or to an oracle for the optimum. -/
def HasPolynomialKernel (m : Metric) (o : Objective) : Prop :=
  ∃ (K : List Bool → Instance) (p : Polynomial ℕ), IsPolyTime K ∧ ∀ w,
    let d := ((bitDecode (α := Instance) w).map Prod.snd).getD 0
    let out := K w
    wellFormed out.1 = true ∧ language m o none w = accepts m o none out ∧
      (bitEncode out).length ≤ p.eval d ∧ out.2 ≤ p.eval d

/-- Polynomial decision kernels for all five MEDIAN metrics, with no bound on the
number of input permutations except that imposed by the actual encoding. The source states
this for its four move metrics and its own breakpoint distance; for `.breakpoint`, whose
count differs from the source's, it is stated here without a source. -/
public theorem_wanted median_polynomialKernel (m : Metric) : HasPolynomialKernel m .median

/-- A common framed adjacency is retained by some median under block interchange or
transposition. The existential is not a claim about *every* median. -/
public theorem_wanted exists_median_preserving_adjacency (m : Move)
    (hm : m = .blockInterchange ∨ m = .transposition) (rows : List (List ℕ))
    (hrows : wellFormed rows = true) (e : ℕ × ℕ)
    (he : ∀ x ∈ rows, e ∈ (frame x).zip (frame x).tail) :
    ∃ s, IsOptimal (.moves m) .median s rows ∧ e ∈ (frame s).zip (frame s).tail

/-- One finite-state deterministic machine decides CLOSEST on every word within
`poly(|w|) * (d+2)^(c*(d+1))` steps, for a constant `c` and the encoded radius `d`.
The shifts include `d = 0,1` without changing the `O*(d^{O(d)})` bound. Unlike a
decision kernel this assertion puts no polynomial-in-`d` bound on any reduced input. -/
public theorem_wanted closest_time (m : Move)
    (hm : m = .swap ∨ m = .shortBlock ∨ m = .blockInterchange) :
    ∃ (k states c : ℕ) (p : Polynomial ℕ) (tm : _root_.Turing.MultiTapeTM k Bool (Fin states)),
      ∀ w,
        let d := ((bitDecode (α := Instance) w).map Prod.snd).getD 0
        tm.Computes w [language (.moves m) .closest none w] ∧
          tm.RunsInTime w (p.eval w.length * (d + 2) ^ (c * (d + 1)))

/-- For each of the five CLOSEST decisions, a polynomial kernel for the radius implies
`NP ⊆ coNP/poly`. This is not an unconditional impossibility result, and does not rule
out the fixed-parameter algorithms. The source states this for its four move metrics and its
own breakpoint distance; for `.breakpoint`, whose count differs from the source's, it is stated
here without a source. -/
public theorem_wanted closest_kernel_implies_advice (m : Metric) :
    HasPolynomialKernel m .closest →
      NP ⊆ WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted.coNPPoly

end Cslib.Complexity.PermutationConsensus
