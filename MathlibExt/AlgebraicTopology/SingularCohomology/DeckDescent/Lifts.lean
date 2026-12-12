/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import MathlibExt.Analysis.Convex.StdSimplexHull

/-!
# Orbits of lifted singular simplices in a quotient covering
-/

@[expose] public noncomputable section
open CategoryTheory Opposite Topology Convexity
open scoped Simplicial

universe u v
namespace DeckCochains

abbrev singular (X : TopCat.{u}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌
variable {E X : TopCat.{u}} (p : E ⟶ X) {G : Type v} [Group G] [MulAction G E]
variable (h : IsQuotientCoveringMap p G)

abbrev project {n : ℕ} : singular E n → singular X n := (TopCat.toSSet.map p).app _

def move (g : G) : E ⟶ E := TopCat.ofHom ⟨(g • ·), h.continuous_const_smul g⟩

lemma move_one : move p h 1 = 𝟙 E := TopCat.ext fun x => one_smul G x
lemma move_mul (g k : G) : move p h (g * k) = move p h k ≫ move p h g :=
  TopCat.ext fun x => mul_smul g k x
lemma move_proj (g : G) : move p h g ≫ p = p := TopCat.ext fun _ => h.map_smul g

abbrev shift (g : G) {n : ℕ} : singular E n → singular E n :=
  (TopCat.toSSet.map (move p h g)).app _

lemma project_shift (g : G) {n : ℕ} (t : singular E n) : project p (shift p h g t) = project p t :=
  congrArg (fun k : E ⟶ X => (TopCat.toSSet.map k).app _ t) (move_proj p h g)

private abbrev Δ (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private abbrev ev {Y : TopCat.{u}} {n : ℕ} (t : singular Y n) : C(Δ n, Y) := Y.toSSetObjEquiv _ t

private def simplexHomeo (n : ℕ) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph

include h in
/-- **Every base simplex lifts through a quotient covering.** For a quotient covering, the
map on singular simplices is surjective in every degree. Neither a finite number of sheets nor
a global section of the covering is required.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.1, printed p. 329, for lifts through a universal
cover. The assertion for arbitrary quotient coverings is derived here. -/
lemma project_surjective (n : ℕ) : Function.Surjective (project p (n := n)) := by
  let z : Δ n := .single 0
  have cv := MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights
    (𝕜 := ℝ) (ι := Fin (n + 1))
  have := cv.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (Δ n) := (simplexHomeo n).symm.locallyPathConnectedSpace
  have := cv.contractibleSpace (Set.range_nonempty _)
  have : ContractibleSpace (Δ n) := (simplexHomeo n).contractibleSpace
  intro s; obtain ⟨a, ha⟩ := h.surjective (ev s z)
  obtain ⟨t, ⟨_, ht⟩, _⟩ := h.isCoveringMap.existsUnique_continuousMap_lifts (ev s) z a ha
  let e := E.toSSetObjEquiv (op ⦋n⦌)
  refine ⟨e.symm t, (X.toSSetObjEquiv _).injective ?_⟩; ext y
  change p (e (e.symm t) y) = ev s y; rw [e.apply_symm_apply]; exact congrFun ht y

/-- **Two lifts of a singular simplex differ by a unique element of the acting group.**
In a quotient covering by a group, two singular simplices with the same projection are related by
one element of the acting group. Conversely, translating a simplex leaves its projection
unchanged. The group may be infinite.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.1, printed p. 329, for the orbit of lifts in a
universal cover. The uniqueness statement for any quotient covering is derived here. -/
theorem same_projection {n : ℕ} (a b : singular E n) :
    project p a = project p b ↔ ∃! g : G, shift p h g a = b := by
  let z : Δ n := .single 0
  have cv := MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights
    (𝕜 := ℝ) (ι := Fin (n + 1))
  have := cv.contractibleSpace (Set.range_nonempty _)
  have : ContractibleSpace (Δ n) := (simplexHomeo n).contractibleSpace
  constructor
  · intro eq
    have atz : p (ev b z) = p (ev a z) := congrArg (fun s => ev s z) eq.symm
    obtain ⟨g, hg⟩ := h.apply_eq_iff_mem_orbit.mp atz
    refine ⟨g, ?_, ?_⟩
    · apply (E.toSSetObjEquiv _).injective; apply DFunLike.coe_injective
      apply h.isCoveringMap.eq_of_comp_eq (ev (shift p h g a)).continuous (ev b).continuous _ z hg
      exact congrArg (fun s => ⇑(ev s)) ((project_shift p h g a).trans eq)
    · intro k hk; have := h.isCancelSMul
      exact IsCancelSMul.right_cancel' k g (ev a z)
        ((congrArg (fun s => ev s z) hk).trans hg.symm)
  · rintro ⟨g, rfl, _⟩; exact (project_shift p h g a).symm

end DeckCochains
