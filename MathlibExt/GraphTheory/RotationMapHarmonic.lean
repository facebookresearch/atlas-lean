/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
import MathlibExt.Probability.MarkovChain.AbelResolvent
import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Harmonic functions on connected regular multigraphs

Positive transition probabilities detect the steps of the underlying graph. The finite Markov
chain maximum principle therefore identifies the fixed space. Symmetry lets us read its
dimension as algebraic multiplicity, even for a periodic walk.
-/

public section

namespace MathlibExt.Combinatorics.RotationMap

open Matrix SimpleGraph Finset

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty L]

private abbrev supportGraph (G : RotationMap V L) :=
  SimpleGraph.fromRel fun v w ↦ ∃ i : L, (G.rot (v, i)).1 = w

private noncomputable abbrev transition (G : RotationMap V L) :=
  (Fintype.card L : ℝ)⁻¹ • G.adjMatrix

omit [Nonempty L] in
private theorem transition_action (G : RotationMap V L) (f : V → ℝ) :
    (transition G) *ᵥ f = G.normalizedWalk f := by
  rw [smul_mulVec]
  funext v
  exact (G.normalizedWalk_eq_mulVec f v).symm

omit [Fintype V] [DecidableEq V] in
private theorem fixed_iff [Finite V] (G : RotationMap V L) (hc : (supportGraph G).Connected)
    (f : V → ℝ) : G.normalizedWalk f = f ↔ ∃ a : ℝ, f = fun _ ↦ a := by
  classical
  let := Fintype.ofFinite V
  have hdegree : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  let P := transition G
  have hP : P ∈ rowStochastic ℝ V := by
    refine ⟨fun i j ↦ ?_, (transition_action G _).trans (G.normalizedWalk_const 1)⟩
    change 0 ≤ (Fintype.card L : ℝ)⁻¹ * ((Finset.univ.filter _).card : ℝ)
    positivity
  have dart {v w : V} (i : L) (hi : (G.rot (v, i)).1 = w) : 0 < P v w :=
    mul_pos (inv_pos.mpr hdegree)
      (Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩))
  have step {v w : V} (h : (supportGraph G).Adj v w) : 0 < P v w := by
    rcases h.2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact dart i hi
    · have hsym := congrArg (fun M : Matrix V V ℝ ↦ M v w) G.adjMatrix_transpose
      change G.adjMatrix w v = G.adjMatrix v w at hsym
      change 0 < (Fintype.card L : ℝ)⁻¹ * G.adjMatrix v w
      rw [← hsym]
      exact dart j hj
  constructor
  · intro hf
    obtain ⟨r⟩ := hc.nonempty
    refine ⟨f r, funext fun v ↦ ?_⟩
    apply MathlibExt.Probability.AbelResolvent.eq_of_mulVec_eq_self_of_reachable hP
      (r := r) _ ((transition_action G f).trans hf) v
    intro x
    exact (exists_pow_apply_pos_iff_reflTransGen hP.1 x r).mpr <|
      Relation.ReflTransGen.mono (r := (supportGraph G).Adj) (fun _ _ h ↦ step h) x r
        ((reachable_iff_reflTransGen x r).mp (hc x r))
  · rintro ⟨a, rfl⟩
    exact G.normalizedWalk_const a

/-- **Maximum principle for the walk on a connected regular multigraph.**
Let a rotation map describe a finite multigraph of degree $D>0$ whose underlying simple graph
is connected. Its walk $W$ averages a real function over the $D$ labels at each vertex, counting
neighbours with multiplicity. A function satisfies $Wf=f$ if and only if it is constant, and
$1$ has algebraic multiplicity one in the characteristic polynomial of $W$.

Sources:
- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed.,
  [Lemma 1.16, pp. 12–13](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=28): for an
  irreducible transition matrix, a function harmonic at every state is constant.
  Lemma 12.1(ii) and Lemma 12.2(i), p. 161, and display (12.7), p. 163: for an irreducible
  transition matrix the eigenfunctions with eigenvalue $1$ are the constants; a reversible
  transition matrix has an orthonormal basis of real eigenfunctions, with eigenvalues labeled
  $1=\lambda_1>\lambda_2\ge\cdots\ge\lambda_{|\mathcal X|}\ge-1$. Exercise 1.2, p. 17: random walk
  on a graph is irreducible if and only if the graph is connected; Remark 1.11, p. 9, allows
  loops and multiple edges. The rotation-map formulation is proved here.
- S. Hoory, N. Linial and A. Wigderson, *Expander Graphs and Their Applications*, §2.3, p. 453
  and §3.1, p. 459 (not read; unverified). -/
theorem normalizedWalk_fixed_iff_const_and_one_simple (G : RotationMap V L)
    (hc : (SimpleGraph.fromRel fun v w ↦ ∃ i : L, (G.rot (v, i)).1 = w).Connected) :
    (∀ f : V → ℝ, G.normalizedWalk f = f ↔ ∃ a : ℝ, f = fun _ ↦ a) ∧
      (((Fintype.card L : ℝ)⁻¹ • G.adjMatrix).charpoly.rootMultiplicity 1 = 1) := by
  refine ⟨fixed_iff G hc, ?_⟩
  let P := transition G
  let W : Module.End ℝ (EuclideanSpace ℝ V) := P.toEuclideanLin
  let e : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ 1)
  have hs : W.IsSymmetric := by
    apply isSymmetric_toEuclideanLin_iff.mpr
    apply Matrix.IsHermitian.smul _ (by simp)
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using G.adjMatrix_transpose
  have act (f : EuclideanSpace ℝ V) : WithLp.ofLp (W f) = G.normalizedWalk (WithLp.ofLp f) :=
    transition_action G _
  have hspan : W.eigenspace 1 = Submodule.span ℝ {e} := by
    ext f
    rw [Module.End.mem_eigenspace_iff, one_smul, Submodule.mem_span_singleton]
    constructor
    · intro hf
      obtain ⟨a, ha⟩ := (fixed_iff G hc _).mp ((act f).symm.trans (congrArg WithLp.ofLp hf))
      exact ⟨a, PiLp.ext fun v ↦ by simpa [e] using (congrFun ha v).symm⟩
    · rintro ⟨a, rfl⟩
      apply WithLp.ofLp_injective 2
      rw [act]
      apply (fixed_iff G hc _).mpr
      exact ⟨a, funext fun v ↦ by simp [e]⟩
  have hne : e ≠ 0 := by
    obtain ⟨v⟩ := hc.nonempty
    intro hz
    have := congrArg (fun x : EuclideanSpace ℝ V ↦ x v) hz
    simp [e] at this
  have hchar : W.charpoly = P.charpoly := by
    change P.toEuclideanLin.charpoly = _
    rw [toEuclideanLin_eq_toLin_orthonormal, charpoly_toLin]
  change P.charpoly.rootMultiplicity 1 = 1
  rw [← hchar, ← LinearMap.finrank_maxGenEigenspace_eq,
    hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, hspan, finrank_span_singleton hne]

end MathlibExt.Combinatorics.RotationMap
