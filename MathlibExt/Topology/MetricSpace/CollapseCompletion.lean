/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.MetricSpace.CollapseCauchy
public import MathlibExt.Topology.MetricSpace.CollapseDescent
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Tactic

/-! # Completion commutes with metric collapse -/
noncomputable section
open Function Metric TopologicalSpace Set UniformSpace Topology
namespace MetricCollapse
variable {X : Type*} [MetricSpace X] (A : Closeds X)

public def completedSet : Closeds (Completion X) :=
  Closeds.closure (((↑) : X → Completion X) '' (A : Set X))

public theorem completedSet_coe : (completedSet A : Set (Completion X)) =
    closure (((↑) : X → Completion X) '' (A : Set X)) := by rfl

public theorem mem_completedSet {x : X} (h : x ∈ A) : (x : Completion X) ∈ completedSet A := by
  change _ ∈ closure _; exact subset_closure (mem_image_of_mem _ h)

public theorem infDist_completedSet (x : X) :
    infDist (x : Completion X) (completedSet A) = infDist x A := by
  rw [completedSet_coe, infDist_closure, infDist_image Completion.coe_isometry]

public def intoCompletion : Space A → Space (completedSet A) :=
  descend A (fun x ↦ project (completedSet A) (x : Completion X)) .vertex

public theorem intoCompletion_project (x : X) :
    intoCompletion A (project A x) = project (completedSet A) (x : Completion X) :=
  descend_project A _ _ (fun _ hx ↦ project_mem _ (mem_completedSet A hx)) x

public theorem intoCompletion_vertex : intoCompletion A .vertex = .vertex := descend_vertex ..

variable [Nonempty A]
public instance completedSet_nonempty : Nonempty (completedSet A) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  exact ⟨⟨(a.val : Completion X), mem_completedSet A a.property⟩⟩

public theorem intoCompletion_isometry : Isometry (intoCompletion A) := by
  apply Isometry.of_dist_eq; intro p q
  obtain ⟨x, rfl⟩ := project_surjective A p; obtain ⟨y, rfl⟩ := project_surjective A q
  simp only [intoCompletion_project, dist_project, infDist_completedSet, Completion.dist_eq]

public theorem intoCompletion_dense : DenseRange (intoCompletion A) := by
  apply DenseRange.of_comp (g := project A)
  rw [show intoCompletion A ∘ project A = project (completedSet A) ∘ ((↑) : X → Completion X)
    from funext (intoCompletion_project A)]
  exact (project_surjective _).denseRange.comp Completion.denseRange_coe
    (project_lipschitz _).continuous

/-- **Metric completion commutes with collapsing a nonempty closed set.**
The completion of the metric collapse is isometric to the metric collapse of the completed
ambient space by the closure of the image of the original closed set.

Source: Derived here for the one-set collapse in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, *Elementary Topology: Problem Textbook*, English author edition, §22′2,
p. 117 ([PDF](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)). -/
public def completionEquiv : Completion (Space A) ≃ᵢ Space (completedSet A) := by
  let e := Completion.extension (intoCompletion A)
  have h : Isometry e := (intoCompletion_isometry A).completion_extension
  have d : DenseRange e := by
    apply DenseRange.of_comp (g := ((↑) : Space A → Completion (Space A)))
    simpa only [comp_def, e, Completion.extension_coe (intoCompletion_isometry A).uniformContinuous]
      using intoCompletion_dense A
  -- The extension contains a dense image and its complete domain gives a closed range.
  have full := h.isClosedEmbedding.isClosed_range.closure_eq.symm.trans
    (denseRange_iff_closure_range.mp d)
  have onto : Surjective e := range_eq_univ.mp full
  exact { Equiv.ofBijective e ⟨h.injective, onto⟩ with isometry_toFun := h }

public theorem completionEquiv_coe (p : Space A) :
    completionEquiv A (p : Completion (Space A)) = intoCompletion A p :=
  Completion.extension_coe (intoCompletion_isometry A).uniformContinuous p

/-- **The completion isometry on original collapse classes.**
Let $A$ be a nonempty closed subset of a metric space $X$, let $\iota : X \to \widehat X$ be the
embedding into the completion, and let $B$ be the closure of $\iota(A)$. For every $x \in X$,
the isometric equivalence `completionEquiv` from the completion of $X/A$ onto $\widehat X/B$
sends $[x]$, viewed in the completion of $X/A$, to $[\iota(x)]$.

Source: Derived here for the one-set collapse in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, *Elementary Topology: Problem Textbook*, English author edition, §22′2,
p. 117 ([PDF](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)). -/
public theorem completionEquiv_project (x : X) :
    completionEquiv A (project A x : Completion (Space A)) =
      project (completedSet A) (x : Completion X) :=
  (completionEquiv_coe A (project A x)).trans (intoCompletion_project A x)

/-- **Which missing points of the ambient completion are absorbed by collapse?**
Let $A$ be a nonempty closed subset of a metric space $X$, and let $X/A$ be $X$ with $A$ collapsed
to one point, with distance $d_A([x],[y]) = \min\{d(x,y),\ d(x,A)+d(y,A)\}$.
Let $\iota : X \to \widehat X$ be the embedding into the completion. Then $X/A$ is complete if
and only if every point of $\widehat X$ outside $\iota(X)$ lies in the closure of $\iota(A)$.

Source: Derived here for the one-set collapse in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, *Elementary Topology: Problem Textbook*, English author edition, §22′2,
p. 117 ([PDF](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)). -/
public theorem complete_iff_missing : CompleteSpace (Space A) ↔
    ∀ y : Completion X, y ∉ range ((↑) : X → Completion X) → y ∈ completedSet A := by
  constructor
  · intro h y missing
    have closed := (intoCompletion_isometry A).isClosedEmbedding.isClosed_range
    have full := closed.closure_eq.symm.trans
      (denseRange_iff_closure_range.mp (intoCompletion_dense A))
    obtain ⟨p, hp⟩ := range_eq_univ.mp full (project (completedSet A) y)
    obtain ⟨x, rfl⟩ := project_surjective A p
    rw [intoCompletion_project, project_eq] at hp
    exact hp.elim (fun he ↦ (missing ⟨x, he⟩).elim) And.right
  · intro absorb
    have onto : Surjective (intoCompletion A) := by
      intro p; obtain ⟨y, rfl⟩ := project_surjective (completedSet A) p
      by_cases h : y ∈ range ((↑) : X → Completion X)
      · obtain ⟨x, rfl⟩ := h; exact ⟨project A x, intoCompletion_project A x⟩
      · exact ⟨.vertex, (intoCompletion_vertex A).trans (project_mem _ (absorb y h)).symm⟩
    exact ((intoCompletion_isometry A).isUniformInducing.completeSpace_congr onto).mpr inferInstance

end MetricCollapse
end
