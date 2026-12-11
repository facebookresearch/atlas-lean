/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Equiangular lines with a fixed angle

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
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Combinatorics.EquiangularLinesFixedAngle`
— annals_equiangular_lines_fixed_angle (manifest
`manifests/problems/annals_equiangular_lines_fixed_angle.toml`, rev 1, submitter Justus Springer,
status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted`
namespace. Mathematical
statements are unchanged. Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, `Equiangular
lines with a fixed angle`, Annals of Math, 194 (3) 2021. Statement taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2021-194-3-EquiangularLinesFixedAngle.lean
Further changes: the `theorem_wanted` was replaced by a theorem with a proof, and the module
moved from `WantedExt` to `MathlibExt`; the statements are unchanged.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Star.Real
import MathlibExt.Combinatorics.EquiangularLines.Gram
import MathlibExt.Combinatorics.EquiangularLines.LowerBound
import MathlibExt.Combinatorics.EquiangularLines.Switching
import MathlibExt.Combinatorics.EquiangularLines.UpperBound

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted
/-!
# Main Statement from Equiangular lines with a fixed angle

We formalise the statement of the main result from Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and
Y. Zhao, `Equiangular lines with a fixed angle`, Annals of Math, 194 (3) 2021, and prove it.

The proof follows the source: a family of equiangular unit vectors is switched to one whose graph
of negative inner products has bounded degree (Theorem 2.1, `exists_signs_degree_le`); its Gram
matrix is $2\alpha(\lambda I - A_G + J/2)$ (Lemma 3.1, `gramForm_negGraph`); the spectral argument
of Section 3 (`exists_card_le_of_gramForm`), which uses the sublinear eigenvalue multiplicity of
Theorem 2.2 (`exists_finrank_ker_le`), bounds the number of vectors; and the construction of
Proposition 3.2 (`exists_graph_gramForm_of_spectralRadius`, `exists_finset_of_gramForm`) gives
the matching lower bound.
-/

set_option autoImplicit false

namespace EquiangularLinesFixedAngle

open Filter

open scoped RealInnerProductSpace

/-- **Equiangular systems of unit vectors.** For a real number $\alpha$ and a natural number $d$,
an equiangular system with inner product $\pm\alpha$ in $\mathbb{R}^d$ is a set of unit vectors in
$d$-dimensional Euclidean space such that any two distinct vectors $x$ and $y$ in it satisfy
$|\langle x, y \rangle| = \alpha$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, `Equiangular lines with a fixed angle`,
Annals of Math, 194 (3) 2021, third paragraph of the introduction. -/
structure EquiangularLines (α : ℝ) (d : ℕ) where
  /-- The set of unit vectors in `d`-dimensional Euclidean space. -/
  carrier : Set (EuclideanSpace ℝ (Fin d))
  norm : ∀ x ∈ carrier, ‖x‖ = 1
  angle : carrier.Pairwise fun x y ↦ |⟪x, y⟫| = α

/-- **Maximum number of equiangular lines.** For a real number $\alpha$ and a natural number $d$,
$N_\alpha(d)$ is the supremum, taken in $\mathbb{N}$, of the cardinalities of the equiangular
systems of unit vectors in $\mathbb{R}^d$ with inner product $\pm\alpha$. Here an infinite set
counts as having cardinality $0$, and a set of natural numbers that is not bounded above has
supremum $0$.

For $0 \le \alpha < 1$ these cardinalities are at most $\binom{d+1}{2}$ by Gerzon's bound, and a
system contains at most one of $x$ and $-x$, so $N_\alpha(d)$ is the maximum number of lines
through the origin in $\mathbb{R}^d$ with pairwise angle $\arccos \alpha$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, `Equiangular lines with a fixed angle`,
Annals of Math, 194 (3) 2021, third paragraph of the introduction. -/
noncomputable def N (α : ℝ) (d : ℕ) : ℕ := ⨆ E : EquiangularLines α d, E.carrier.ncard

open Classical in
/-- **Spectral radius order.** For a real number $\lambda$, the spectral radius order
$k(\lambda) \in \mathbb{N} \cup \{\infty\}$ is the least natural number $k$ such that some simple
graph on $k$ vertices has an adjacency matrix with spectral radius $\max(\lambda, 0)$, and
$k(\lambda) = \infty$ if there is no such graph.

The source defines $k(\lambda)$ only for $\lambda > 0$, where $\max(\lambda, 0) = \lambda$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, `Equiangular lines with a fixed angle`,
Annals of Math, 194 (3) 2021, Definition 1.1. -/
noncomputable def spectralRadiusOrder (lambda : ℝ) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | ∃ G : SimpleGraph (Fin k), spectralRadius ℝ (G.adjMatrix ℝ) = .ofReal lambda}, k

/-
Note that if `λ > 0` then `spectralRadiusOrder λ` cannot be `0` or `1`, because the spectral
radius of the adjacency matrix of any graph with no edges is `0`. So our subtractions
and divisions below are not pathological.
-/

open MathlibExt.Combinatorics.EquiangularLines

/-- A graph whose adjacency matrix has positive spectral radius has at least two vertices. -/
private lemma two_le_of_spectralRadius {μ : ℝ} (hμ : 0 < μ) {m : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (h : spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ) : 2 ≤ m := by
  by_contra hm
  rw [not_le] at hm
  have hA : H.adjMatrix ℝ = 0 := by
    ext i j
    have hij : i = j := by
      have := i.isLt
      have := j.isLt
      exact Fin.ext (by omega)
    subst hij
    simp
  have h0 : topEig H Set.univ = 0 := by
    refine le_antisymm ?_ (topEig_nonneg H _)
    apply Real.sSup_nonpos
    rintro _ ⟨x, -, rfl⟩
    simp [adjQuad, hA]
  rw [spectralRadius_adjMatrix, h0, ENNReal.ofReal_zero] at h
  have := ENNReal.ofReal_eq_zero.1 h.symm
  linarith

open Classical in
/-- A graph on `m` vertices with spectral radius `μ` bounds the spectral radius order by `m`. -/
private lemma spectralRadiusOrder_le {μ : ℝ} {m : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (h : spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ) :
    spectralRadiusOrder μ ≤ m := by
  unfold spectralRadiusOrder
  refine iInf₂_le m ⟨H, ?_⟩
  convert h using 3

open Classical in
/-- A finite spectral radius order is attained by a graph. -/
private lemma exists_of_spectralRadiusOrder_lt_top {μ : ℝ} (h : spectralRadiusOrder μ < ⊤) :
    ∃ (H : SimpleGraph (Fin (spectralRadiusOrder μ).toNat)) (_ : DecidableRel H.Adj),
      spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ := by
  set S := {k : ℕ | ∃ G : SimpleGraph (Fin k), spectralRadius ℝ (G.adjMatrix ℝ) = .ofReal μ}
    with hS
  have hne : S.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    apply h.ne
    unfold spectralRadiusOrder
    rw [← hS, hem]
    simp
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have heq : spectralRadiusOrder μ = (sInf S : ℕ) := by
    apply le_antisymm
    · unfold spectralRadiusOrder
      exact iInf₂_le _ hmem
    · unfold spectralRadiusOrder
      exact le_iInf₂ fun k hk => by exact_mod_cast Nat.sInf_le hk
  rw [heq, ENat.toNat_natCast]
  obtain ⟨G, hG⟩ := hmem
  exact ⟨G, inferInstance, hG⟩

/-- The upper bound of `exists_card_le_of_gramForm`, transferred to equiangular systems after
switching them to bounded degree. -/
private lemma card_le_of_equiangular {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Δ : ℕ}
    (hΔ : ∀ (d N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖v i‖ = 1) → (∀ i j, i ≠ j → |inner ℝ (v i) (v j)| = α) →
      ∃ s : Fin N → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
        ∀ i, (negGraph (fun j => s j • v j) α).degree i ≤ Δ)
    {ε : ℝ} (k C : ℕ)
    (hC : ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ Δ) →
      (gramForm G ((1 - α) / (2 * α))).PosSemidef →
      (gramForm G ((1 - α) / (2 * α))).rank ≤ d →
      (Fintype.card V : ℝ) ≤ d + 1 + ε * Fintype.card V + C ∨
        ((Fintype.card V : ℝ) * (k - 1) ≤ k * ((d : ℝ) - 1) ∧
          ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
            spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal ((1 - α) / (2 * α))))
    {d : ℕ} (E : EquiangularLines α d) :
    (E.carrier.ncard : ℝ) ≤ d + 1 + ε * E.carrier.ncard + C ∨
      ((E.carrier.ncard : ℝ) * (k - 1) ≤ k * ((d : ℝ) - 1) ∧
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
          spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal ((1 - α) / (2 * α))) := by
  by_cases hfin : E.carrier.Finite
  swap
  · left
    rw [Set.Infinite.ncard hfin]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    positivity
  set s := hfin.toFinset with hs
  have hncard : E.carrier.ncard = s.card := Set.ncard_eq_toFinset_card _ hfin
  let v : Fin s.card → EuclideanSpace ℝ (Fin d) := fun i => (s.equivFin.symm i : _)
  have hvmem : ∀ i, v i ∈ E.carrier := fun i =>
    (Set.Finite.mem_toFinset hfin).1 (s.equivFin.symm i).2
  have hv1 : ∀ i, ‖v i‖ = 1 := fun i => E.norm _ (hvmem i)
  have hvα : ∀ i j, i ≠ j → |inner ℝ (v i) (v j)| = α := by
    intro i j hij
    refine E.angle (hvmem i) (hvmem j) ?_
    intro h
    apply hij
    exact s.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨σ, hσ, hdeg⟩ := hΔ d s.card v hv1 hvα
  set w : Fin s.card → EuclideanSpace ℝ (Fin d) := fun j => σ j • v j with hw
  have hσabs : ∀ i, |σ i| = 1 := fun i => by rcases hσ i with h | h <;> simp [h]
  have hw1 : ∀ i, ‖w i‖ = 1 := fun i => by simp [hw, norm_smul, hσabs, hv1]
  have hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α := by
    intro i j hij
    simp only [hw, real_inner_smul_left, real_inner_smul_right, abs_mul, hσabs, one_mul]
    exact hvα i j hij
  obtain ⟨hpsd, hrank⟩ := gramForm_negGraph hα.1 w hw1 hwα
  have := hC d (Fin s.card) (negGraph w α) hdeg hpsd hrank
  simpa [hncard] using this

/-- An equiangular system realizing a graph with a positive semidefinite Gram form. -/
private lemma exists_lines_of_gramForm {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {d : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpsd : (gramForm G ((1 - α) / (2 * α))).PosSemidef)
    (hrank : (gramForm G ((1 - α) / (2 * α))).rank ≤ d) :
    ∃ E : EquiangularLines α d, E.carrier.ncard = Fintype.card V := by
  obtain ⟨s, hcard, hnorm, hpair⟩ := exists_finset_of_gramForm hα G hpsd hrank
  exact ⟨⟨s, fun x hx => hnorm x hx, hpair⟩, by rw [Set.ncard_coe_finset, hcard]⟩

/-- The Gram form of the empty graph is positive semidefinite for `μ ≥ 0`. -/
private lemma posSemidef_gramForm_bot {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) :
    (gramForm (⊥ : SimpleGraph (Fin d)) μ).PosSemidef := by
  have hJ : (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.vecMulVec (fun _ => (1 : ℝ)) (star fun _ => (1 : ℝ)) := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  have h1 : (μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hμ
  have h2 : ((1 / 2 : ℝ) •
      (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    rw [hJ]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num)
  have : gramForm (⊥ : SimpleGraph (Fin d)) μ =
      μ • (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / 2 : ℝ) • Matrix.of fun _ _ => (1 : ℝ) := by
    simp [gramForm]
  rw [this]
  exact h1.add h2

/--
**Equiangular lines with a fixed angle.** Fix a real number $\alpha$ with $0 < \alpha < 1$, let
$\lambda = (1 - \alpha)/(2\alpha)$ and let $k = k(\lambda)$ be the spectral radius order of
$\lambda$. Let $N_\alpha(d)$ be the maximum number of equiangular lines in $\mathbb{R}^d$ with
common angle $\arccos \alpha$. Then:
(a) if $k < \infty$, then $N_\alpha(d) = \lfloor k(d - 1)/(k - 1) \rfloor$ for all sufficiently
large $d$;
(b) if $k = \infty$, then $N_\alpha(d) = d + o(d)$ as $d \to \infty$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, `Equiangular lines with a fixed angle`,
Annals of Math, 194 (3) 2021. Statement taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2021-194-3-EquiangularLinesFixedAngle.lean Via
leanprover/lean-eval@38361be, problem `annals_equiangular_lines_fixed_angle`.
-/
public theorem theorem_1_2 (α : ℝ) (hα : α ∈ Set.Ioo 0 1) :
    let k := spectralRadiusOrder ((1 - α) / (2 * α))
    (k < ⊤ → ∀ᶠ d in atTop, N α d = ⌊(k.toNat * (d - 1) : ℝ) / (k.toNat - 1 : ℝ)⌋₊) ∧
    (k = ⊤ → ∃ e : ℕ → ℝ, e =o[atTop] (Nat.cast : ℕ → ℝ) ∧ ∀ d, N α d = d + e d) := by
  intro k
  set μ := (1 - α) / (2 * α) with hμdef
  have hμ : 0 < μ := div_pos (by linarith [hα.2]) (by linarith [hα.1])
  obtain ⟨Δ, hΔ⟩ := exists_signs_degree_le hα
  -- A uniform bound, for boundedness of the supremum.
  obtain ⟨C₀, hC₀⟩ := exists_card_le_of_gramForm hμ Δ (by norm_num : (0 : ℝ) < 1 / 2) 2
    (fun m H _ h => two_le_of_spectralRadius hμ H h)
  have hbound : ∀ d (E : EquiangularLines α d), E.carrier.ncard ≤ 2 * (d + 1 + C₀) := by
    intro d E
    have hn := card_le_of_equiangular hα hΔ 2 C₀ hC₀ E
    have : (E.carrier.ncard : ℝ) ≤ 2 * (d + 1 + C₀) := by
      rcases hn with hn | ⟨hn, -⟩
      · linarith
      · push_cast at hn
        nlinarith
    exact_mod_cast this
  have hbdd : ∀ d, BddAbove (Set.range fun E : EquiangularLines α d => E.carrier.ncard) :=
    fun d => ⟨2 * (d + 1 + C₀), by rintro _ ⟨E, rfl⟩; exact hbound d E⟩
  have hlow : ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (gramForm G μ).PosSemidef → (gramForm G μ).rank ≤ d →
      Fintype.card V ≤ N α d := by
    intro d V _ _ G _ hpsd hrank
    obtain ⟨E, hE⟩ := exists_lines_of_gramForm hα G hpsd hrank
    rw [← hE]
    exact le_ciSup (hbdd d) E
  have hne : ∀ d, Nonempty (EquiangularLines α d) := fun d =>
    ⟨⟨∅, by simp, by simp⟩⟩
  have hup : ∀ d b, (∀ E : EquiangularLines α d, E.carrier.ncard ≤ b) → N α d ≤ b :=
    fun d b h => ciSup_le h
  have hNd : ∀ d, d ≤ N α d := by
    intro d
    have := hlow d (Fin d) ⊥ (posSemidef_gramForm_bot hμ.le)
      ((Matrix.rank_le_card_width _).trans (by simp))
    simpa using this
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · -- (a) finite spectral radius order
    set kk := k.toNat with hkkdef
    obtain ⟨H, _, hH⟩ := exists_of_spectralRadiusOrder_lt_top hk
    have hk2 : 2 ≤ kk := two_le_of_spectralRadius hμ H hH
    have hkk : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ → kk ≤ m := by
      intro m H' _ h
      have := spectralRadiusOrder_le H' h
      exact ENat.toNat_le_of_le_natCast this
    have hK : (2 : ℝ) ≤ kk := by exact_mod_cast hk2
    set ε : ℝ := 1 / (4 * kk) with hε
    have hεpos : 0 < ε := by positivity
    obtain ⟨C, hC⟩ := exists_card_le_of_gramForm hμ Δ hεpos kk hkk
    refine eventually_atTop.2 ⟨2 * kk * (C + 3) + 1, fun d hd => ?_⟩
    have hd1 : 1 ≤ d := by omega
    have hdR : (2 * kk * (C + 3) + 1 : ℝ) ≤ d := by exact_mod_cast hd
    apply le_antisymm
    · -- upper bound
      apply hup
      intro E
      apply Nat.le_floor
      have hK1 : (0 : ℝ) < kk - 1 := by linarith
      rw [le_div_iff₀ hK1]
      rcases card_le_of_equiangular hα hΔ kk C hC E with hn | ⟨hn, -⟩
      · set n : ℝ := (E.carrier.ncard : ℝ)
        have hn0 : 0 ≤ n := Nat.cast_nonneg _
        have h4 : n * (4 * kk - 1) ≤ 4 * kk * (d + 1 + C) := by
          have hεk : 4 * (kk : ℝ) * ε = 1 := by
            rw [hε]; field_simp
          nlinarith
        have h4' : (0 : ℝ) < 4 * kk - 1 := by linarith
        have hmid : 4 * (kk : ℝ) * (kk - 1) * (d + 1 + C) ≤ (4 * kk - 1) * kk * (d - 1) := by
          have : 4 * ((kk : ℝ) - 1) * (d + 1 + C) ≤ (4 * kk - 1) * (d - 1) := by nlinarith
          nlinarith
        have : (4 * (kk : ℝ) - 1) * (n * (kk - 1)) ≤ (4 * kk - 1) * (kk * (d - 1)) := by
          nlinarith
        nlinarith
      · linarith
    · -- lower bound
      obtain ⟨V, _, _, G, _, hcard, hpsd, hrank⟩ :=
        exists_graph_gramForm_of_spectralRadius hμ H hH hd1
      have hle := hlow d V G hpsd hrank
      rw [hcard] at hle
      refine le_trans (le_of_eq ?_) hle
      obtain ⟨b, hb⟩ : ∃ b, kk = b + 1 := ⟨kk - 1, by omega⟩
      have hb1 : 1 ≤ b := by omega
      have hdsub : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hd1, Nat.cast_one]
      rw [hb, hdsub]
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb1
      have hb0 : (b : ℝ) ≠ 0 := hbR.ne'
      have : ((b + 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) / (((b + 1 : ℕ) : ℝ) - 1) =
          ((d - 1 : ℕ) : ℝ) / (b : ℝ) + ((d - 1 : ℕ) : ℝ) := by
        have hsub : ((b + 1 : ℕ) : ℝ) - 1 = b := by push_cast; ring
        rw [hsub]
        field_simp
        push_cast
        ring
      rw [this, Nat.floor_add_natCast (div_nonneg (Nat.cast_nonneg _) hbR.le),
        Nat.floor_div_eq_div,
        show (spectralRadiusOrder ((1 - α) / (2 * α))).toNat = b + 1 from hb,
        Nat.add_sub_cancel, add_comm]
  · -- (b) infinite spectral radius order
    refine ⟨fun d => (N α d : ℝ) - d, ?_, fun d => by ring⟩
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set ε : ℝ := min (c / 4) (1 / 2) with hε
    have hεpos : 0 < ε := lt_min (by positivity) (by norm_num)
    obtain ⟨C, hC⟩ := exists_card_le_of_gramForm hμ Δ hεpos 0 (fun _ _ _ _ => Nat.zero_le _)
    have hnoH : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
        spectralRadius ℝ (H.adjMatrix ℝ) ≠ ENNReal.ofReal μ := by
      intro m H _ h
      have := spectralRadiusOrder_le H h
      rw [show spectralRadiusOrder μ = ⊤ from hk] at this
      exact absurd this (by simp)
    refine eventually_atTop.2 ⟨⌈2 * (1 + C) * (1 + c / 2) / c⌉₊, fun d hd => ?_⟩
    have hdR : 2 * (1 + C) * (1 + c / 2) / c ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hd)
    have hX : ∀ E : EquiangularLines α d,
        (E.carrier.ncard : ℝ) ≤ d + (1 + C) + c / 2 * (d + 1 + C) := by
      intro E
      rcases card_le_of_equiangular hα hΔ 0 C hC E with hn | ⟨-, m, H, _, hH⟩
      · set n : ℝ := (E.carrier.ncard : ℝ)
        have hn0 : 0 ≤ n := Nat.cast_nonneg _
        have hε2 : ε ≤ 1 / 2 := min_le_right _ _
        have hεc : ε ≤ c / 4 := min_le_left _ _
        have hn2 : n ≤ 2 * (d + 1 + C) := by nlinarith
        nlinarith
      · exact absurd hH (hnoH m H _)
    have hNle : (N α d : ℝ) ≤ d + (1 + C) + c / 2 * (d + 1 + C) := by
      have hX0 : 0 ≤ (d : ℝ) + (1 + C) + c / 2 * (d + 1 + C) := by positivity
      have : N α d ≤ ⌊(d : ℝ) + (1 + C) + c / 2 * (d + 1 + C)⌋₊ :=
        hup d _ fun E => Nat.le_floor (hX E)
      exact (Nat.cast_le.2 this).trans (Nat.floor_le hX0)
    have hNge : (d : ℝ) ≤ N α d := by exact_mod_cast hNd d
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hd0]
    have : 2 * (1 + C) * (1 + c / 2) ≤ c * d := by
      rw [div_le_iff₀ hc] at hdR
      linarith
    nlinarith

end EquiangularLinesFixedAngle

end MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted
