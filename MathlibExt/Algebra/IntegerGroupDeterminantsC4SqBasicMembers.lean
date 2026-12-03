/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.CirculantDetFour
import Mathlib.Tactic.Ring

/-!
# Basic integer group determinants of `C₄ × C₄`

For each integer `m`, four explicit coefficient tables realize the four families of Lemma 20.
We add `m` to every entry of each table and evaluate the group determinant using the
four-by-four circulant factors.

## References

* Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for C_4^2*,
  INTEGERS 24 (2024), Article A30, pp. 1–21, Lemma 20 (pp. 17–18).
  https://math.colgate.edu/~integers/y30/y30.pdf
* For Corollaries 1 and 2 of that paper we use `circulantDetFour_eq` and
  `c4Sq_groupDet_eq_prod_circulantDetFour` from `MathlibExt.LinearAlgebra.Matrix.CirculantDetFour`.
-/

namespace MetaMathlibExt

open Matrix

@[expose] public section

/-- **Integer group determinants.** For a finite group $G$, written additively and not
necessarily commutative, $S(G)$ is the set of integers $\det(x_{g - h})_{g, h \in G}$, where $x$
ranges over all functions $G \to \mathbb{Z}$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Section 1 (definition of `S(G)`). -/
public def integerGroupDeterminants (G : Type*) [AddGroup G] [Fintype G] [DecidableEq G] :
    Set ℤ :=
  Set.range fun x : G → ℤ => (circulant x).det

/-- **$1$ is an integer group determinant.** For every finite group $G$, written additively,
$1 \in S(G)$, where $S(G)$ is the set of integer group determinants of $G$: the indicator
function of the identity element gives the identity matrix.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Section 1 (definition of `S(G)`). -/
public theorem one_mem_integerGroupDeterminants (G : Type*) [AddGroup G] [Fintype G]
    [DecidableEq G] : (1 : ℤ) ∈ integerGroupDeterminants G :=
  ⟨Pi.single 0 1, by simp⟩

end

private theorem circulantDetFour_eq_apply (f : Fin 4 → ℂ) :
    circulantDetFour f =
      ((f 0 + f 2) ^ 2 - (f 1 + f 3) ^ 2) *
        ((f 0 - f 2) ^ 2 + (f 1 - f 3) ^ 2) := by
  have h : f = ![f 0, f 1, f 2, f 3] := by
    funext j
    fin_cases j <;> rfl
  conv_lhs => rw [h]
  exact circulantDetFour_eq ..

private theorem cast_det_circulant (a : Fin 4 × Fin 4 → ℤ) :
    ((circulant a).det : ℂ) = (circulant fun p => (a p : ℂ)).det := by
  let f := Int.castRingHom ℂ
  change f (circulant a).det = _
  rw [RingHom.map_det]
  congr 1

-- The row is the first coordinate r; the column is s (the paper uses r + 4s).
private def witness (m : ℤ) (b : Fin 4 → Fin 4 → ℤ) (p : Fin 4 × Fin 4) : ℤ :=
  m + b p.1 p.2

private theorem det_witness (m : ℤ) (b : Fin 4 → Fin 4 → ℤ) :
    ((circulant (witness m b)).det : ℂ) =
      ∏ k : Fin 4, circulantDetFour fun r : Fin 4 =>
        ∑ s : Fin 4, Complex.I ^ (k.val * s.val) * ((m : ℂ) + (b r s : ℂ)) := by
  rw [cast_det_circulant, c4Sq_groupDet_eq_prod_circulantDetFour]
  simp only [witness, Int.cast_add]

/-- **Basic integer group determinants of $C_4^2$.** For every integer $m$, the integers
$16m + 1$, $2^{16} (4m + 1)$, $2^{16} (4m - 1)$ and $2^{16} \cdot 2m$ all lie in the set
$S(C_4^2)$ of integer group determinants of $C_4^2 = \mathbb{Z}/4 \times \mathbb{Z}/4$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 20 (`integers-2024-A30-lem-20`). -/
public theorem c4Sq_integerGroupDeterminants_basic_members (m : ℤ) :
    16 * m + 1 ∈ integerGroupDeterminants (Fin 4 × Fin 4) ∧
      2 ^ 16 * (4 * m + 1) ∈ integerGroupDeterminants (Fin 4 × Fin 4) ∧
      2 ^ 16 * (4 * m - 1) ∈ integerGroupDeterminants (Fin 4 × Fin 4) ∧
      2 ^ 16 * (2 * m) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  refine ⟨⟨witness m ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0]], ?_⟩,
    ⟨witness m ![![2, 0, 1, 0], ![0, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 0, 0, 0]], ?_⟩,
    ⟨witness m ![![1, 0, 0, 0], ![0, -1, 0, -1], ![0, 0, 0, -1],
      ![-1, 0, -1, 0]], ?_⟩,
    ⟨witness m ![![1, 0, 1, 0], ![0, 0, -1, -1], ![0, 0, 0, 0],
      ![0, 0, 0, 0]], ?_⟩⟩
  all_goals
    apply (Int.cast_injective (α := ℂ))
    rw [det_witness, Fin.prod_univ_four]
    simp only [circulantDetFour_eq_apply, Fin.sum_univ_four]
    norm_num
    -- Only frequency zero depends on m after polynomial normalization.
    ring_nf
  all_goals
    norm_num
    ring

end MetaMathlibExt
