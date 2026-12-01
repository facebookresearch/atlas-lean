/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Negative triangles in tripartite weighted graphs

Three rectangular matrices describe the edges between independently indexed parts `I`, `J`,
and `K`. Edge weights are integers, with `⊤` representing absent edges. A negative triangle
requires three present edges and a strictly negative total. Detection asks whether a negative
triangle exists, and all-pairs detection collects the pairs in `I × J` with a witness in `K`.
The parts need not be finite or equally sized, and there is no uniform bound on the integer weights.

## References

* Virginia Vassilevska Williams and R. Ryan Williams, *Subcubic Equivalences Between Path,
  Matrix, and Triangle Problems*, Journal of the ACM 65(5), Article 27 (2018), pp. 27:1–27:38.
  See §2, “Negative Triangles Over Structures” (p. 27:7), for the triangle inequality and
  detection, and the paragraph after Lemma 4.2 (p. 27:16) for the all-pairs question. We use
  ordinary integer addition and encode missing edges with `⊤`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Matrix

variable {I J K : Type*}

private def triangleWeight (a b c : WithTop ℤ) (u v : Fin 3) : WithTop ℤ :=
  if u = 0 ∧ v = 1 then a
  else if u = 1 ∧ v = 2 then b
  else if u = 2 ∧ v = 0 then c
  else ⊤

/-- **Negative triangle.** For extended-integer edge-weight matrices `A`, `B`, and `C` indexed
by `I × K`, `K × J`, and `I × J` respectively, `IsNegativeTriangle A B C i j k` holds exactly
when the three edges selected by `(i, j, k)` are present and `A i k + B k j + C i j` is strictly
negative. An entry of `⊤` denotes an absent edge and rules out the triangle. The selected edges
are viewed as a three-edge cycle on distinct vertices representing `i`, `k`, and `j`.

This is the integer-addition case of Virginia Vassilevska Williams and R. Ryan Williams,
*Subcubic Equivalences Between Path, Matrix, and Triangle Problems*, §2, “Negative Triangles
Over Structures” (p. 27:7), with no finiteness or uniform weight bound required. -/
public def IsNegativeTriangle (A : Matrix I K (WithTop ℤ)) (B : Matrix K J (WithTop ℤ))
    (C : Matrix I J (WithTop ℤ)) (i : I) (j : J) (k : K) : Prop :=
  FloydWarshall.IsNegativeCycle (triangleWeight (A i k) (B k j) (C i j)) [0, 1, 2, 0]

/-- **Negative triangle by its weight.** The triple `(i, j, k)` is a negative triangle exactly
when `A i k + B k j + C i j < 0` in `WithTop ℤ`. Any `⊤` entry makes the sum `⊤`, which fails
this strict comparison. -/
public theorem isNegativeTriangle_iff (A : Matrix I K (WithTop ℤ)) (B : Matrix K J (WithTop ℤ))
    (C : Matrix I J (WithTop ℤ)) (i : I) (j : J) (k : K) :
    IsNegativeTriangle A B C i j k ↔ A i k + B k j + C i j < 0 := by
  rw [IsNegativeTriangle, FloydWarshall.isNegativeCycle_triangle_iff
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)]
  simp (config := { decide := true }) [triangleWeight]

/-- **Negative triangle detection.** The instance given by the three edge matrices is positive
if some `i : I`, `j : J`, and `k : K` form a negative triangle. In particular, if any part is
empty, the predicate is false. See Virginia Vassilevska Williams and R. Ryan Williams,
*Subcubic Equivalences Between Path, Matrix, and Triangle Problems*, §2 (p. 27:7). -/
public def HasNegativeTriangle (A : Matrix I K (WithTop ℤ)) (B : Matrix K J (WithTop ℤ))
    (C : Matrix I J (WithTop ℤ)) : Prop :=
  ∃ i j k, IsNegativeTriangle A B C i j k

/-- **All-pairs negative triangle detection.** The output is the set of ordered pairs `(i, j)`
in `I × J` for which some `k : K` forms a negative triangle with `i` and `j`. If any part is
empty, the set is empty. See Virginia Vassilevska Williams and R. Ryan Williams,
*Subcubic Equivalences Between Path, Matrix, and Triangle Problems*, the paragraph after
Lemma 4.2 (p. 27:16). -/
public def negativeTrianglePairs (A : Matrix I K (WithTop ℤ)) (B : Matrix K J (WithTop ℤ))
    (C : Matrix I J (WithTop ℤ)) : Set (I × J) :=
  {p | ∃ k, IsNegativeTriangle A B C p.1 p.2 k}

/-- **Membership in the all-pairs output.** A pair `(i, j)` belongs to the output exactly when
there is a third vertex `k : K` making `(i, j, k)` a negative triangle. -/
public theorem mem_negativeTrianglePairs {A : Matrix I K (WithTop ℤ)} {B : Matrix K J (WithTop ℤ)}
    {C : Matrix I J (WithTop ℤ)} {i : I} {j : J} :
    (i, j) ∈ negativeTrianglePairs A B C ↔ ∃ k, IsNegativeTriangle A B C i j k :=
  Iff.rfl

/-- **Detection via the all-pairs output.** There is a negative triangle if and only if the
set of pairs in `I × J` that lie on a negative triangle is nonempty. -/
public theorem hasNegativeTriangle_iff {A : Matrix I K (WithTop ℤ)} {B : Matrix K J (WithTop ℤ)}
    {C : Matrix I J (WithTop ℤ)} :
    HasNegativeTriangle A B C ↔ (negativeTrianglePairs A B C).Nonempty := by
  constructor
  · rintro ⟨i, j, k, h⟩
    exact ⟨(i, j), mem_negativeTrianglePairs.mpr ⟨k, h⟩⟩
  · rintro ⟨⟨i, j⟩, h⟩
    obtain ⟨k, hk⟩ := mem_negativeTrianglePairs.mp h
    exact ⟨i, j, k, hk⟩

end Cslib.Algorithms.Lean.Matrix
