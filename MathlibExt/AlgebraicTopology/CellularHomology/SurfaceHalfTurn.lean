/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.SurfaceHalfTurn
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cellular chains for the commutator polygon half-turn

Orient edges from their named sheet. Use the signed edge occurrences of the geometric
attaching loop, not the abelianization of the word downstairs: two belt lifts then differ
by the boundary of an individual face.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace SurfaceHalfTurn

variable (g : ℕ)
abbrev Ed := Handle g × Bool × Bool
abbrev E := Ed g → ℤ
abbrev Pair := Bool → ℤ
abbrev T : ℕ → ModuleCat ℤ
  | 0 | 2 => ModuleCat.of ℤ Pair
  | 1 => ModuleCat.of ℤ (E g)
  | _ + 3 => ModuleCat.of ℤ (Fin 0 → ℤ)

abbrev oneEdge (k : Handle g) (e s : Bool) : E g := Pi.single (k, e, s) 1

def edgeBoundary : E g →ₗ[ℤ] Pair := LinearMap.pi fun s =>
  (LinearMap.proj (0, false, !s) : E g →ₗ[ℤ] ℤ) - LinearMap.proj (0, false, s)

lemma edgeBoundary_single (k : Handle g) (e s : Bool) :
    edgeBoundary g (oneEdge g k e s) = Pi.single (target g s k e) 1 - Pi.single s 1 := by
  ext t; by_cases hk : k = 0 <;> cases s <;> cases t <;> cases e <;>
    simp [edgeBoundary, oneEdge, target, hk, eq_comm]

def occurrence (s : Bool) (k : Handle g) (j : Fin 4) : E g :=
  let v := oneEdge g k (letter j) (edgeSheet g s k j)
  if positive j then v else -v

def faceWord (s : Bool) : E g := ∑ k, ∑ j, occurrence g s k j

/-- **Boundary of a lifted commutator polygon.** Lift the usual surface polygon so that
only the first crossing letter changes sheet. The signed edge sum around the polygon on
sheet $s$ is the belt loop on the other sheet minus the belt loop on $s$. The other
commutators and the forward and backward crossings contribute no net edge.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the homologous
central loops. The boundary in the two-face presentation is derived here. -/
theorem faceWord_eq (s : Bool) : faceWord g s = oneEdge g 0 true (!s) - oneEdge g 0 true s := by
  rw [faceWord, Fin.sum_univ_succ]; simp only [Fin.sum_univ_four, occurrence, letter, positive,
    edgeSheet, Fin.succ_ne_zero, false_and, true_and, ↓reduceIte]
  simp; abel

def faceBoundary : Pair →ₗ[ℤ] E g := Fintype.linearCombination ℤ (faceWord g)

lemma faceBoundary_apply (z : Pair) (k : Handle g) (e s : Bool) :
    faceBoundary g z (k, e, s) = if k = 0 ∧ e = true then z (!s) - z s else 0 := by
  rw [faceBoundary, Fintype.linearCombination_apply, Fintype.sum_bool, faceWord_eq, faceWord_eq]
  by_cases hk : k = 0 <;> cases e <;> cases s <;>
    simp [oneEdge, hk, eq_comm] <;> ring

abbrev bd : (n : ℕ) → T g (n + 1) ⟶ T g n
  | 0 => ModuleCat.ofHom (edgeBoundary g)
  | 1 => ModuleCat.ofHom (faceBoundary g)
  | _ + 2 => 0

/-- **Integral cellular complex of the sheet-exchanged polygons.** There are two oriented
faces, two vertices, and two lifts of each directed edge. The edge boundary is endpoint minus
start, and the face boundary counts the directed sides of the actual attaching word.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the surface half-turn.
The marked chain model with two polygonal faces is derived here. -/
abbrev chains : ChainComplex (ModuleCat ℤ) ℕ := ChainComplex.of (T g) (bd g) fun n => by
  match n with
  | 0 => apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; ext s
         change faceBoundary g z (0, false, !s) - faceBoundary g z (0, false, s) = 0
         simp [faceBoundary_apply]
  | 1 => exact zero_comp
  | _ + 2 => exact zero_comp

lemma chains_d (n : ℕ) : (chains g).d (n + 1) n = bd g n := ChainComplex.of_d ..

abbrev flipEdge (x : Ed g) : Ed g := (x.1, x.2.1, !x.2.2)
abbrev cellsMap : (n : ℕ) → T g n ⟶ T g n
  | 0 | 2 => ModuleCat.ofHom (LinearMap.funLeft ℤ ℤ Bool.not)
  | 1 => ModuleCat.ofHom (LinearMap.funLeft ℤ ℤ (flipEdge g))
  | _ + 3 => 𝟙 _

/-- **The half-turn acts on the cellular complex by exchanging sheets.** Each vertex, edge
and face is taken to its other lift with its parameter orientation unchanged. These signed
incidence maps therefore commute with the cellular boundary in every degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the surface rotation.
The cellular chain map in the lifted polygon coordinates is derived here. -/
def cellularRotation : chains g ⟶ chains g := ChainComplex.ofHom (cellsMap g) fun n => by
  rw [chains_d]; match n with
  | 0 => apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; ext s; cases s <;> rfl
  | 1 => apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; ext ⟨k,e,s⟩
         change faceBoundary g (fun t => z (!t)) (k,e,s) = faceBoundary g z (k,e,!s)
         simp only [faceBoundary_apply]
  | _ + 2 => exact (comp_zero).trans zero_comp.symm

lemma cellularRotation_f (n : ℕ) : (cellularRotation g).f n = cellsMap g n := rfl

/-- **Exchange of the parameterized cells and their oriented generators.** For each
vertex, edge and face, applying the homeomorphism to its parameterization exchanges the
sheet and keeps the parameters. The cellular chain map exchanges the corresponding oriented
unit vectors with coefficient $+1$. The two sectors mentioned by the face equation have
the same radial and angular coordinates in the two lifted polygons.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.C, Example 2C.4, printed pp. 181–182, for the orientation-preserving
rotation. The parameterized cell equations in this presentation are derived here. -/
theorem rotation_cells (s : Bool) (k : Handle g) (e : Bool) (j : Fin 4)
    (u r : unitInterval) :
    (rotation g (pt g (vtx g s)) = pt g (vtx g (!s)) ∧
      (cellularRotation g).f 0 (Pi.single s 1) = (Pi.single (!s) 1 : Pair)) ∧
    (rotation g (pt g (edge g s k e u)) = pt g (edge g (!s) k e u) ∧
      (cellularRotation g).f 1 (oneEdge g k e s) = oneEdge g k e (!s)) ∧
    (rotation g (pt g (sector g s k j u r)) = pt g (sector g (!s) k j u r) ∧
      (cellularRotation g).f 2 (Pi.single s 1) = (Pi.single (!s) 1 : Pair)) := by
  have hs : (fun t => (Pi.single s 1 : Pair) (!t)) = Pi.single (!s) 1 := by
    funext t; cases s <;> cases t <;> simp
  refine ⟨⟨rotation_mk .., hs⟩, ⟨rotation_mk .., ?_⟩, ⟨rotation_mk .., hs⟩⟩
  apply funext; rintro ⟨l,d,t⟩
  change oneEdge g k e s (l,d,!t) = oneEdge g k e (!s) (l,d,t)
  by_cases hk : k = l <;> by_cases he : e = d <;> cases s <;> cases t <;>
    simp [oneEdge, hk, he, Ne.symm, eq_comm]

lemma belt_cycle (s : Bool) : (chains g).d 1 0 (oneEdge g 0 true s) = 0 := by
  rw [chains_d]; change edgeBoundary g (oneEdge g 0 true s) = 0
  simp [edgeBoundary_single, target]

end SurfaceHalfTurn
