/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Spencer-Szemerédi-Trotter unit-distance upper bound

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit 38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Combinatorics.UnitDistanceUpperBound` — unit_distance_upper_bound (manifest
`manifests/problems/unit_distance_upper_bound.toml`, rev 1, submitter Kim Morrison, status archived)
— distributed under the Apache License, Version 2.0. lean-eval ships no `NOTICE` file. Changes made:
converted each `@[eval_problem]` theorem into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with `Batteries.Util.ProofWanted`, inlined any
`LeanEval` helper modules, and placed the declarations in the
`MathlibExt.Combinatorics.UnitDistanceUpperBoundWanted` namespace; later proved the theorem and
moved both declarations, with unchanged names, to this `MathlibExt` module. Mathematical statements
are unchanged. Source: J. Spencer, E. Szemerédi, W. T. Trotter Jr., *Unit distances in the Euclidean
plane*, in Graph Theory and Combinatorics (Cambridge 1983), Academic Press, 1984. Short
crossing-number proof: L. A. Székely, *Crossing numbers and hard Erdős problems in discrete
geometry*, Combin. Probab. Comput. 6 (1997). Best constant: P. Ágoston, D. Pálvölgyi, *An improved
constant factor for the unit distance problem*, Studia Sci. Math. Hungar. 59 (2022).
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Geometry.Metric
import MathlibExt.Geometry.OrderedUnorderedUnitDistances
import MathlibExt.Geometry.UnitCircleIncidence

/-!
# The Spencer–Szemerédi–Trotter unit-distance bound

For a finite set `P ⊆ ℝ²` write `ν(P) := #{ {x, y} ⊆ P : ‖x − y‖ = 1 }` for the number of unordered
unit-distance pairs in `P` (`unitDist`). Spencer, Szemerédi and Trotter (1984) proved
`ν(P) = O(|P|^{4/3})`. The proof here is Székely's: the ordered unit-distance pairs of `P` are
incidences between `P` and the unit circles centred at the points of `P`, so the bound follows from
the incidence bound for points and unit circles
(`UnitCircleIncidenceBoundWanted.unit_circle_incidence_bound`).

## Main result

* `UnitDistanceUpperBoundWanted.Combinatorics.unit_distance_upper_bound`

## References

* J. Spencer, E. Szemerédi, W. T. Trotter Jr., *Unit distances in the Euclidean plane*, in Graph
  Theory and Combinatorics (Cambridge 1983), Academic Press, 1984.
* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combinatorics,
  Probability and Computing 6 (1997), 353–358.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.UnitDistanceUpperBoundWanted

namespace Combinatorics

set_option linter.dupNamespace false in
/-- **Number of unit-distance pairs in a planar point set.** For a finite set $P$ of points in the
Euclidean plane $\mathbb{R}^2$, the number of unit-distance pairs of $P$ is the number of unordered
pairs of points of $P$ at distance exactly $1$.

The distance is the Euclidean one, $\sqrt{(x_1 - y_1)^2 + (x_2 - y_2)^2}$ for $x = (x_1, x_2)$ and
$y = (y_1, y_2)$, not the largest coordinate difference used by the product metric on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable abbrev unitDist (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ := unitDistNum P

set_option linter.dupNamespace false in
/-- **Spencer–Szemerédi–Trotter unit distance bound.** There is a constant $C > 0$ such that every
finite set of $n$ points in the Euclidean plane $\mathbb{R}^2$ has at most $C n^{4/3}$ unordered
pairs of points at distance exactly $1$.

Source: J. Spencer, E. Szemerédi, W. T. Trotter Jr., *Unit distances in the Euclidean plane*, in
Graph Theory and Combinatorics (Cambridge 1983), Academic Press, 1984. Short crossing-number proof:
L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
Comput. 6 (1997). Best constant: P. Ágoston, D. Pálvölgyi, *An improved constant factor for the unit
distance problem*, Studia Sci. Math. Hungar. 59 (2022). Via leanprover/lean-eval@38361be, problem
`unit_distance_upper_bound`. -/
public theorem unit_distance_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        (unitDist P : ℝ) ≤ C * (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
  obtain ⟨C, hC, hbound⟩ :=
    MathlibExt.Geometry.UnitCircleIncidenceBoundWanted.unit_circle_incidence_bound
  refine ⟨3 * C / 2, by positivity, fun P => ?_⟩
  have hcount : ((P.product P).filter fun pair => dist pair.1 pair.2 = 1).card =
      2 * unitDistNum P := by
    convert MathlibExt.Geometry.OrderedUnorderedUnitDistances.ordered_unit_distance_count P
  have h := hbound P P ((P.product P).filter fun pair => dist pair.1 pair.2 = 1)
    (fun x hx => Finset.mem_filter.mpr (Finset.mem_filter.mp hx))
  rw [hcount] at h
  push_cast at h
  have hexp : (2 : ℝ) / 3 + 2 / 3 = 4 / 3 := by norm_num
  rw [← Real.rpow_add' (Nat.cast_nonneg P.card) (show (2 : ℝ) / 3 + 2 / 3 ≠ 0 by norm_num),
    hexp] at h
  have hn : (P.card : ℝ) ≤ (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
    rcases Nat.eq_zero_or_pos P.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.zero_rpow (by norm_num)]
    · have h1 : (1 : ℝ) ≤ P.card := by exact_mod_cast h0
      calc (P.card : ℝ) = (P.card : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (P.card : ℝ) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hCn := mul_le_mul_of_nonneg_left hn hC.le
  change (unitDistNum P : ℝ) ≤ _
  linarith

end Combinatorics

end MathlibExt.Combinatorics.UnitDistanceUpperBoundWanted
