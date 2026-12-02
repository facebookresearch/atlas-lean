/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# Minimum s-t cuts of a set function

For a finite vertex type with decidable equality and a set function into a linearly ordered
abelian group, minimize the function only over sets containing the source but not the sink.
A minimum exists for distinct terminals; ties have the same value. Neither symmetry under
complement nor submodularity is needed. The motivating example is the cut-capacity function
of an undirected graph with nonnegative real weights: it is symmetric and submodular.

## References

* R. E. Gomory and T. C. Hu, *Multi-Terminal Network Flows*, Journal of the Society for
  Industrial and Applied Mathematics 9(4) (1961), 551–570, for the network setting.
* David P. Williamson, *Network Flow Algorithms*, Cambridge University Press (2019), §3.2
  and §3.4 (Lemma 3.32 and the discussion of equation (3.2)), and Exercise 3.4(b)–(c). The cut
  objective here is generalized from graph capacities to arbitrary set functions.
-/

public section

namespace Cslib.Algorithms.Lean.Graph

open Finset
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted
  (IsSTCut isSTCut_iff cutCapacity cutCapacity_compl_of_symmetric
    cutCapacity_singleton_deficit_mono)
open MaxNTimesCoverage (IsSubmodular isSubmodular_iff_monotoneOn_singleton_deficit)

variable {V β : Type*} [Fintype V] [DecidableEq V]

/-- **Minimum s-t cut of a set function.** Let `V` be finite with decidable equality and
`f : Finset V → β` take values in a linearly ordered abelian group. A set `X` is a minimum
`s`–`t` cut exactly when `s ∈ X`, `t ∉ X`, and `f X ≤ f Y` for every set `Y` with `s ∈ Y`
and `t ∉ Y`. In particular, coincident terminals have no cut. Ties are allowed, and neither
symmetry nor submodularity is assumed. This generalizes the graph cut objective in David P.
Williamson, *Network Flow Algorithms*, §3.2 and §3.4 (Lemma 3.32). -/
def IsMinimumSTCut [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (f : Finset V → β) (s t : V) (X : Finset V) : Prop :=
  IsSTCut s t X ∧ ∀ Y, IsSTCut s t Y → f X ≤ f Y

variable [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

/-- On a finite vertex type with decidable equality, for `f` valued in a linearly ordered
abelian group, `X` is a minimum `s`-`t` cut for `f` exactly when it is an `s`-`t` cut whose
value is at most the value of every `s`-`t` cut. -/
theorem isMinimumSTCut_iff {f : Finset V → β} {s t : V} {X : Finset V} :
    IsMinimumSTCut f s t X ↔ IsSTCut s t X ∧ ∀ Y, IsSTCut s t Y → f X ≤ f Y := Iff.rfl

/-- **Existence of a minimum s-t cut.** On a finite vertex type with decidable equality,
a set function into a linearly ordered abelian group has a minimum cut between any two
distinct vertices. The feasible family is nonempty because it contains `{s}`. -/
theorem exists_isMinimumSTCut (f : Finset V → β) {s t : V} (hst : s ≠ t) :
    ∃ X, IsMinimumSTCut f s t X := by
  classical
  let cuts : Finset (Finset V) := univ.filter (IsSTCut s t)
  have hmem {X : Finset V} : X ∈ cuts ↔ IsSTCut s t X := by simp [cuts]
  have hnonempty : (cuts.image f).Nonempty :=
    ⟨f {s}, mem_image.mpr ⟨{s}, hmem.mpr (isSTCut_iff.mpr (by simp [hst.symm])), rfl⟩⟩
  obtain ⟨X, hX, hvalue⟩ := mem_image.mp (min'_mem _ hnonempty)
  refine ⟨X, hmem.mp hX, fun Y hY => ?_⟩
  rw [hvalue]
  exact min'_le _ _ (mem_image.mpr ⟨Y, hmem.mpr hY, rfl⟩)

/-- **Minimum s-t cut value.** For a finite vertex type with decidable equality, a set
function into a linearly ordered abelian group, and distinct terminals `s` and `t`,
`minSTCutValue f s t hst` is $\lambda_f(s,t)$: the value of any minimum `s`–`t` cut.
It is undefined for coincident terminals (the argument `hst : s ≠ t` is required), and ties
have no effect on the value. See David P. Williamson, *Network Flow Algorithms*, §3.4,
Lemma 3.32, for the graph capacity case. -/
noncomputable def minSTCutValue (f : Finset V → β) (s t : V) (hst : s ≠ t) : β :=
  f (exists_isMinimumSTCut f hst).choose

/-- **Value of a minimizing cut.** For a finite vertex type with decidable equality, a set
function into a linearly ordered abelian group, and distinct terminals, any minimum cut
has value $\lambda_f(s,t)$, even if the minimizing set is not unique. -/
theorem minSTCutValue_eq {f : Finset V → β} {s t : V} {X : Finset V} (hst : s ≠ t)
    (hX : IsMinimumSTCut f s t X) : minSTCutValue f s t hst = f X := by
  let hmin := (exists_isMinimumSTCut f hst).choose_spec
  exact le_antisymm (hmin.2 _ hX.1) (hX.2 _ hmin.1)

/-- **Symmetric set function.** A function on the subsets of a finite vertex type with
decidable equality is symmetric when the value on `V \ X` equals the value on `X` for
every `X`. No order on the codomain is needed. See David P. Williamson, *Network Flow
Algorithms*, §3.4, discussion of equation (3.2). -/
def IsSymmetricSetFunction {α : Type*} (f : Finset V → α) : Prop :=
  ∀ X, f (univ \ X) = f X

/-- On a finite vertex type with decidable equality, `f` is symmetric exactly when it takes the
same value on every finset and its complement. -/
theorem isSymmetricSetFunction_iff {α : Type*} {f : Finset V → α} :
    IsSymmetricSetFunction f ↔ ∀ X, f (univ \ X) = f X := Iff.rfl

/-- **Undirected graph cut capacities are symmetric and submodular.** On a finite vertex
type with decidable equality, let `w` be a symmetric nonnegative real weight matrix (zero
for missing edges; sum the weights of parallel edges). Then its cut-capacity function,
counting each crossing edge once, is symmetric under complementation and submodular in
the diminishing-returns sense. Diagonal weights do not contribute. See David P. Williamson,
*Network Flow Algorithms*, §3.4, discussion of (3.2) and Exercise 3.4(b)–(c). -/
theorem cutCapacity_symmetric_submodular {w : V → V → ℝ}
    (hsym : ∀ u v, w u v = w v u) (hw : ∀ u v, 0 ≤ w u v) :
    IsSymmetricSetFunction (cutCapacity w) ∧ IsSubmodular (cutCapacity w) :=
  ⟨fun X => (cutCapacity_compl_of_symmetric hsym X).symm,
    (isSubmodular_iff_monotoneOn_singleton_deficit _).mpr
      (cutCapacity_singleton_deficit_mono hsym hw)⟩

end Cslib.Algorithms.Lean.Graph
