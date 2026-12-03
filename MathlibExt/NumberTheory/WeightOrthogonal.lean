/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import MathlibExt.NumberTheory.EvenIntersectionSubset

/-!
# Fixed-weight orthogonal vectors over `ZMod 2`

For natural numbers `a` and `m` with `m` even and `2 ^ a ≤ m`, the supports of `a` rows of
length `m + a` give a family of sets in the one-based coordinate interval. A size-`m` subset
meeting each support evenly gives the desired vector by taking its indicator. The weight
already forces nonzeroness, and the Lean statement also permits `a = 0` (no rows).

Under the same hypotheses, the largest dimension of a subspace of `(ZMod 2)^(m + a)`
avoiding weight `m` is `m - 1`. Quotient coordinates give the rows for the upper bound;
the span of the first `m - 1` coordinate vectors attains it. This also covers `a = 0`.

## References

- Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants of `ℤ_n`*,
  INTEGERS 24 (2024), Article A38, pp. 1–16, Lemmas 5.3 and 5.4 (p. 8) and
  Corollaries 5.7 and 5.9 (pp. 8–9).
  https://math.colgate.edu/~integers/y38/y38.pdf
- Simon Griffiths, *The Erdős–Ginzburg–Ziv theorem with units*, Discrete Mathematics 308 (2008),
  pp. 5473–5484, Lemma 2.5 (the original even-intersection result, used here via
  `MetaMathlibExt.exists_card_even_inter` in `MathlibExt.NumberTheory.EvenIntersectionSubset`).
-/

namespace MetaMathlibExt

/-- **A weight-$m$ vector orthogonal to given vectors of $\mathbb{Z}_2^{m+a}$.** Let $a$ and $m$ be
natural numbers with $m$ even and $2^a \le m$, write $\mathbb{Z}_2 = \mathbb{Z}/2\mathbb{Z}$, and
let $v_1, \dots, v_a$ be vectors in $\mathbb{Z}_2^{m+a}$. Then there is a vector
$w \in \mathbb{Z}_2^{m+a}$ with exactly $m$ coordinates equal to $1$ such that
$w \cdot v_i = \sum_j w_j (v_i)_j = 0$ for every $i$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Lemma 5.3 (`integers-2024-A38-lem-5-3`). -/
public theorem exists_weight_orthogonal {a m : ℕ} (hme : Even m) (hm : 2 ^ a ≤ m)
    (v : Fin a → Fin (m + a) → ZMod 2) :
    ∃ w : Fin (m + a) → ZMod 2, (Finset.univ.filter fun j => w j = 1).card = m ∧
      ∀ i, ∑ j, w j * v i j = 0 := by
  let e : Fin (m + a) ↪ ℕ := ⟨fun j => j.val + 1, fun j k h => Fin.ext (Nat.succ.inj h)⟩
  let S (i : Fin a) := Finset.univ.filter fun j => v i j = 1
  obtain ⟨Y, hY, hmY, hEven⟩ := exists_card_even_inter hme hm fun i => (S i).map e
  let T := Finset.univ.filter fun j => e j ∈ Y
  have hT : T.map e = Y := by
    ext k
    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hk
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hY hk)
      have hlt : k - 1 < m + a := by omega
      have he : e ⟨k - 1, hlt⟩ = k := Nat.sub_add_cancel hlo
      refine ⟨⟨k - 1, hlt⟩, ?_, he⟩
      rwa [he]
  let w (j : Fin (m + a)) : ZMod 2 := if e j ∈ Y then 1 else 0
  refine ⟨w, ?_, fun i => ?_⟩
  · have hcard : T.card = m := by rw [← Finset.card_map (f := e), hT, hmY]
    simpa [w, T] using hcard
  · have h : Even (T ∩ S i).card := by
      rw [← Finset.card_map (f := e), Finset.map_inter, hT]
      exact hEven i
    have hfilter : T ∩ S i = Finset.univ.filter (fun j => e j ∈ Y ∧ v i j = 1) := by
      ext j
      simp [T, S]
    rw [hfilter, ← ZMod.natCast_eq_zero_iff_even, Finset.natCast_card_filter] at h
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h
    by_cases hj : e j ∈ Y
    · have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 (v i j) with hv | hv <;> simp [w, hj, hv]
    · simp [w, hj]

/-- **Largest subspaces of $\mathbb{Z}_2^{m+a}$ with no vector of weight $m$.** Let $a$ and $m$ be
natural numbers with $m$ even and $2^a \le m$, and write $\mathbb{Z}_2 = \mathbb{Z}/2\mathbb{Z}$.
The largest dimension of a subspace of $\mathbb{Z}_2^{m+a}$ containing no vector with exactly $m$
coordinates equal to $1$ is $m - 1$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Corollary 5.9 (`integers-2024-A38-cor-5-9`). -/
public theorem max_finrank_avoiding_weight {a m : ℕ} (hme : Even m) (hm : 2 ^ a ≤ m) :
    IsGreatest {d : ℕ | ∃ W : Submodule (ZMod 2) (Fin (m + a) → ZMod 2),
      Module.finrank (ZMod 2) W = d ∧
        ∀ v ∈ W, (Finset.univ.filter fun j => v j = 1).card ≠ m} (m - 1) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Fin (m + a) → ZMod 2
  constructor
  · -- Span the coordinate vectors supported on the first `m - 1` positions.
    have hle : m - 1 ≤ m + a := by omega
    let s := (Finset.univ : Finset (Fin (m - 1))).map (Fin.castLEEmb hle)
    refine ⟨Pi.spanSubset (ZMod 2) (s : Set (Fin (m + a))), ?_, ?_⟩
    · rw [Pi.dim_spanSubset, Set.ncard_coe_finset]
      simp [s]
    · intro v hv
      have hsub : (Finset.univ.filter fun j => v j = 1) ⊆ s := by
        intro j hj
        by_contra hjs
        have hz := Pi.mem_spanSubset_iff.mp hv j hjs
        simpa [hz] using (Finset.mem_filter.mp hj).2
      have hcard := Finset.card_le_card hsub
      simp [s] at hcard
      have hmpos : 0 < m := (pow_pos (by decide) a).trans_le hm
      omega
  · rintro d ⟨W, hW, hav⟩
    show d ≤ m - 1
    by_contra! hd
    -- Use the quotient coordinates as rows, padding with zeros up to `a` rows.
    let b := Module.finrank (ZMod 2) (V ⧸ W)
    have hdim : b + Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) V :=
      W.finrank_quotient_add_finrank
    have hV : Module.finrank (ZMod 2) V = m + a := Module.finrank_fin_fun (ZMod 2)
    rw [hW, hV] at hdim
    have hba : b ≤ a := by omega
    let B := Module.finBasis (ZMod 2) (V ⧸ W)
    let f (i : Fin a) : V →ₗ[ZMod 2] ZMod 2 :=
      if hi : i.val < b then (B.coord ⟨i.val, hi⟩).comp W.mkQ else 0
    obtain ⟨w, hw, horth⟩ := exists_weight_orthogonal hme hm (fun i j => f i (Pi.single j 1))
    have hrow (i : Fin a) : f i w = 0 := by
      have hexp : (∑ j : Fin (m + a), w j • (Pi.single j 1 : V)) = w := by
        simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
          (Pi.basisFun (ZMod 2) (Fin (m + a))).sum_repr w
      rw [← hexp, map_sum]
      simpa only [map_smul, smul_eq_mul] using horth i
    have hzero : B.repr (W.mkQ w) = 0 := by
      ext i
      simpa [f, i.isLt, Module.Basis.coord_apply] using hrow (Fin.castLE hba i)
    have hmem : w ∈ W := by
      apply (Submodule.Quotient.mk_eq_zero W).mp
      apply B.repr.injective
      simpa using hzero
    exact hav w hmem hw

end MetaMathlibExt
