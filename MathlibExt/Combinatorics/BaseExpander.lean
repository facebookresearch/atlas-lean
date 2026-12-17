/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AffinePlaneExpander
public import MathlibExt.Combinatorics.ZigZagExpanderFamily

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit base expander for the zig-zag construction

The zig-zag expander family needs one `(D⁴, D, λ)`-graph with small `λ` as its seed
(O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
constant-degree expanders*, Ann. of Math. 155 (2002), Section 5). Following their Section 5.1,
this file builds one from the affine-plane graphs `AP_q = RotationMap.affinePlane`:

* `RotationMap.isNDLambdaGraph_affinePlane`: over a field with `q` elements, `AP_q` is a
  `(q², q, √(1/q))`-graph (their Lemma 5.1);
* `RotationMap.baseExpander e`: the zig-zag product `(AP_E ⓩ AP_F) ⓩ AP_F` for fields with a
  bijection `e : E ≃ F × F`; `isNDLambdaGraph_baseExpander`: it is a
  `(q⁸, q², 3/q + 2 √(1/q))`-graph, where `q = |F|`, so its degree is `D = q²` and it has `D⁴`
  vertices;
* `RotationMap.equivVertices`: renaming the vertices of a rotation map along a bijection, which
  preserves the `(N, D, λ)` property;
* `RotationMap.exists_baseExpander`: for `q = 2¹¹` (fields `GaloisField 2 11` and
  `GaloisField 2 22`) the bound is below `1/16`, so some rotation map on `Fin (d⁴)` with labels
  `Fin d`, `d ≥ 2`, is a `(d⁴, d, 1/16)`-graph.

Reingold, Vadhan and Wigderson start their Proposition 5.2 from the tensor square `AP_q ⊗ AP_q`
(`q⁴` vertices, degree `q²`, `λ = 1/√q`); the affine-plane graph `AP_{q²}` has the same size and
degree and the better `λ = 1/q`, and avoids the tensor product.
-/

@[expose] public section

open Finset Matrix

namespace MathlibExt.Combinatorics.RotationMap

open MathlibExt.Combinatorics.SpectralExpander

/-- **Spectral bound for the affine-plane graph.** Over a finite field `K` with `q` elements,
`affinePlane K` is a `(q², q, √(1/q))`-graph (O. Reingold, S. Vadhan and A. Wigderson, Ann. of
Math. 155 (2002), Lemma 5.1): the walk form `affinePlane_walkLambda_eq` of the same bound, read
through `isWalkBound_iff_isNDLambdaGraph`. -/
theorem isNDLambdaGraph_affinePlane {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    (affinePlane K).IsNDLambdaGraph (Real.sqrt (1 / Fintype.card K)) := by
  have h := (affinePlane K).walkLambda_isLeast.1
  rw [affinePlane_walkLambda_eq] at h
  exact ((affinePlane K).isWalkBound_iff_isNDLambdaGraph _).mp h

/-- **Base expander from affine planes.** For fields `F` and `E` and a bijection
`e : E ≃ F × F`, the rotation map `(AP_E ⓩ AP_F) ⓩ AP_F`, where `AP_E = affinePlane E` has its
labels renamed by `e` so that they are the vertices of `AP_F = affinePlane F`. When `|F| = q`
(so `|E| = q²`) it has `q⁸` vertices and degree `q²` (the construction of O. Reingold, S. Vadhan
and A. Wigderson, Ann. of Math. 155 (2002), Section 5.1 and Proposition 5.2 with `i = 3`, with the
tensor square `AP_q ⊗ AP_q` replaced by `AP_{q²}`). -/
def baseExpander {F E : Type*} [Field F] [Field E] (e : E ≃ F × F) :
    RotationMap (((E × E) × (F × F)) × (F × F)) (F × F) :=
  (((affinePlane E).relabel e).zigzag (affinePlane F)).zigzag (affinePlane F)

section BaseExpander

variable {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E]

/-- **Spectral bound for the base expander.** If `F` is a finite field with `q` elements and
`e : E ≃ F × F` for a field `E`, then `baseExpander e` is a `(q⁸, q², 3/q + 2 √(1/q))`-graph:
`λ(AP_E) = √(1/q²) = 1/q`, `λ(AP_F) = √(1/q)`, and the zig-zag theorem adds
`λ(AP_F) + λ(AP_F)²` at each of the two products (O. Reingold, S. Vadhan and A. Wigderson, Ann. of
Math. 155 (2002), Lemma 5.1 and Theorem 3.2). -/
theorem isNDLambdaGraph_baseExpander (e : E ≃ F × F) :
    (baseExpander e).IsNDLambdaGraph
      (3 / Fintype.card F + 2 * Real.sqrt (1 / Fintype.card F)) := by
  have hE : Real.sqrt (1 / (Fintype.card E : ℝ)) = 1 / Fintype.card F := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ← one_div_mul_one_div,
      Real.sqrt_mul_self (by positivity)]
  have hsq : Real.sqrt (1 / (Fintype.card F : ℝ)) ^ 2 = 1 / Fintype.card F :=
    Real.sq_sqrt (by positivity)
  have h := (((isNDLambdaGraph_affinePlane (K := E)).relabel e).zigzag
    (isNDLambdaGraph_affinePlane (K := F))).zigzag (isNDLambdaGraph_affinePlane (K := F))
  rw [hE, hsq] at h
  exact h.mono (le_of_eq (by ring))

/-- **The base expander for at least `2048` field elements.** If the field `F` has at least
`2048 = 2¹¹` elements, then `baseExpander e` is a `(q⁸, q², 1/16)`-graph, because
`3/q + 2 √(1/q) ≤ 3/2048 + 2/45 < 1/16`. -/
theorem isNDLambdaGraph_baseExpander_of_le_card (hF : 2048 ≤ Fintype.card F) (e : E ≃ F × F) :
    (baseExpander e).IsNDLambdaGraph (1 / 16) := by
  refine (isNDLambdaGraph_baseExpander e).mono ?_
  have hq : (2048 : ℝ) ≤ Fintype.card F := by exact_mod_cast hF
  have h45 : Real.sqrt (1 / (Fintype.card F : ℝ)) ≤ 1 / 45 := by
    rw [show (1 / 45 : ℝ) = Real.sqrt ((1 / 45) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, one_pow]
    gcongr
    linarith
  have h1 : 3 / (Fintype.card F : ℝ) ≤ 3 / 2048 := by gcongr
  linarith

end BaseExpander

/-- **Renaming the vertices of a rotation map.** For a bijection `e : V ≃ W`, the rotation map on
`W` with `(w, i) ↦ (e u, j)`, where `(u, j) = Rot (e⁻¹ w, i)`: the same multigraph with its
vertices renamed. -/
def equivVertices {V W L : Type*} (G : RotationMap V L) (e : V ≃ W) : RotationMap W L where
  rot p := (e (G.rot (e.symm p.1, p.2)).1, (G.rot (e.symm p.1, p.2)).2)
  rot_rot p := by
    obtain ⟨w, i⟩ := p
    simp [G.rot_rot]

/-- **Renaming the vertices preserves the `(N, D, λ)` property.** A test vector `x` on `W` with
zero sum corresponds to the test vector `x ∘ e` on `V` with zero sum, and both the norm of `x`
and the norm of `A x` are unchanged by the renaming. -/
theorem IsNDLambdaGraph.equivVertices {V W L : Type*} [Fintype V] [Fintype W] [Fintype L]
    [DecidableEq V] [DecidableEq W] {G : RotationMap V L} {lam : ℝ} (h : G.IsNDLambdaGraph lam)
    (e : V ≃ W) : (G.equivVertices e).IsNDLambdaGraph lam := by
  refine ⟨h.1, fun x hx => ?_⟩
  have hmv : ∀ w, ((G.equivVertices e).adjMatrix *ᵥ x) w =
      (G.adjMatrix *ᵥ (x ∘ e)) (e.symm w) := fun w => by
    simp only [adjMatrix_mulVec_apply]; rfl
  have hsum : ∑ v, (x ∘ e) v = 0 := (e.sum_comp x).trans hx
  have hxx : (x ∘ e) ⬝ᵥ (x ∘ e) = x ⬝ᵥ x := by
    simp only [dotProduct]
    exact e.sum_comp (fun w => x w * x w)
  have hAA : ((G.equivVertices e).adjMatrix *ᵥ x) ⬝ᵥ ((G.equivVertices e).adjMatrix *ᵥ x) =
      (G.adjMatrix *ᵥ (x ∘ e)) ⬝ᵥ (G.adjMatrix *ᵥ (x ∘ e)) := by
    simp only [dotProduct, hmv]
    exact e.symm.sum_comp (fun v => (G.adjMatrix *ᵥ (x ∘ e)) v * (G.adjMatrix *ᵥ (x ∘ e)) v)
  rw [hAA, ← hxx]
  exact h.2 (x ∘ e) hsum

/-- **A base expander for the zig-zag construction.** Some rotation map on `Fin (d⁴)` with labels
`Fin d`, `d ≥ 2`, is a `(d⁴, d, 1/16)`-graph. The witness is `baseExpander e` for the finite
fields `F = GaloisField 2 11` and `E = GaloisField 2 22`, with `d = 2²²`
(`isNDLambdaGraph_baseExpander_of_le_card`; O. Reingold, S. Vadhan and A. Wigderson, Ann. of
Math. 155 (2002), Section 5.1). -/
theorem exists_baseExpander :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ H : RotationMap (Fin (d ^ 4)) (Fin d), H.IsNDLambdaGraph (1 / 16) := by
  let : Fintype (GaloisField 2 11) := Fintype.ofFinite _
  let : Fintype (GaloisField 2 22) := Fintype.ofFinite _
  let : DecidableEq (GaloisField 2 11) := Classical.decEq _
  let : DecidableEq (GaloisField 2 22) := Classical.decEq _
  have hF : Fintype.card (GaloisField 2 11) = 2 ^ 11 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 11 (by norm_num)]
  have hE : Fintype.card (GaloisField 2 22) = 2 ^ 22 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 22 (by norm_num)]
  let e : GaloisField 2 22 ≃ GaloisField 2 11 × GaloisField 2 11 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, hE, hF]; norm_num)
  have hG := isNDLambdaGraph_baseExpander_of_le_card (by rw [hF]; norm_num) e
  let eL : GaloisField 2 11 × GaloisField 2 11 ≃ Fin (2 ^ 22) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, hF]; norm_num)
  let eV : ((GaloisField 2 22 × GaloisField 2 22) × (GaloisField 2 11 × GaloisField 2 11)) ×
      (GaloisField 2 11 × GaloisField 2 11) ≃ Fin ((2 ^ 22) ^ 4) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod, hE, hF]; norm_num)
  exact ⟨2 ^ 22, by norm_num, _, (hG.relabel eL).equivVertices eV⟩

end MathlibExt.Combinatorics.RotationMap
