/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GraphicalModels.Identifiability
public import CSLibExt.MachineLearning.GraphicalModels.DoCalculus

@[expose] public section

namespace WantedExt.Biology.BackdoorAdjustmentWanted

open Cslib.MachineLearning.GraphicalModels Convexity Finset

open Classical in
/-- Embed node-specific state spaces in their tagged disjoint union. At correctly tagged
parent tuples the table is pushed forward by the node's inclusion; at other tuples it is
a point mass at a fixed state of that node. The parent lists are unchanged. -/
noncomputable def taggedBayesNet {n : ℕ} (α : Fin n → Type*)
    [∀ k, Nonempty (α k)] (pa : (k : Fin n) → Finset (Fin k))
    (cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) →
      StdSimplex ℝ (α k)) : BayesNet (Σ k, α k) n where
  pa := pa
  cpt k u :=
    if h : ∀ j : pa k, (u j).1 = Fin.castLE k.2.le j.1 then
      (cpt k (fun j => (h j) ▸ (u j).2)).map (Sigma.mk k)
    else StdSimplex.single ⟨k, Classical.arbitrary (α k)⟩

open Classical in
/-- **Joint back-door adjustment.** In a finite causal DAG with finite nonempty
node-specific state spaces, `cpt` gives a normalized nonnegative table for every parent
assignment, including unsupported ones. Observations have the product law `G.joint`;
the causal intervention is `G.mutilateSet A w`, whose truncated product law is
`BayesNet.joint_mutilateSet`.

For pairwise disjoint `A`, `B`, `Z` with `A` and `B` nonempty, assume the existing
back-door criterion for every treatment–outcome pair. It excludes descendants of treatments
from `Z` and blocks every incoming-first simple skeleton path, using collider/descendant
blocking. For the chosen joint treatment assignment `a`, require positivity of its joint
cell with each supported `z`. Then every joint outcome assignment `b` satisfies
`Pᵈᵒ(A=a)(B=b) = ∑_{z : P(Z=z)>0} P(Z=z) P(A=a,B=b,Z=z) / P(A=a,Z=z)`.
Zero-mass strata are omitted; empty `Z` has its single empty assignment of mass one.

The tagged encoding assigns zero probability to incorrectly tagged configurations, both
observationally and under interventions at original states, so the sums over typed
configurations recover the original heterogeneous-state probabilities without full support.
The action/observation test uses outgoing-arrow deletion (`BayesNet.cutOut`) and
d-separation (`BayesNet.DSeparated`), as in `BayesNet.doCalculus_rule2`.

Source: J. Pearl, "Causal diagrams for empirical research", Biometrika 82(4) (1995),
669–688, §3.1, Definition 3 (extension to sets), Theorem 1 and equation (6);
§4.3, Theorem 3, Rule 2, https://doi.org/10.1093/biomet/82.4.669. -/
public theorem_wanted joint_backdoor_adjustment {n : ℕ} (α : Fin n → Type*)
    [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)]
    (pa : (k : Fin n) → Finset (Fin k))
    (cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) →
      StdSimplex ℝ (α k))
    (A B Z : Finset (Fin n)) (hAB : Disjoint A B) (hAZ : Disjoint A Z)
    (hBZ : Disjoint B Z) (hA : A.Nonempty) (hB : B.Nonempty)
    (a : (k : A) → α k.1) :
    letI : Nonempty (Σ k, α k) :=
      ⟨⟨hA.choose, Classical.arbitrary (α hA.choose)⟩⟩
    let G := taggedBayesNet α pa cpt
    let P := fun x : (k : Fin n) → α k => G.joint (fun k => ⟨k, x k⟩)
    ∀ (hbackdoor : ∀ i ∈ A, ∀ j ∈ B, G.BackdoorCriterion i j Z)
      (hpos : ∀ z : (k : Z) → α k.1,
        0 < (∑ x with (fun k : Z => x k.1) = z, P x) →
          0 < (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x)),
    ∀ b : (k : B) → α k.1,
      let w : Fin n → (Σ k, α k) := fun k =>
        ⟨k, if h : k ∈ A then a ⟨k, h⟩ else Classical.arbitrary (α k)⟩
      (∑ x : (k : Fin n) → α k with (fun k : B => x k.1) = b,
        (G.mutilateSet A w).joint (fun k => ⟨k, x k⟩)) =
        ∑ z : (k : Z) → α k.1 with
            0 < (∑ x with (fun k : Z => x k.1) = z, P x),
          (∑ x with (fun k : Z => x k.1) = z, P x) *
            ((∑ x with (fun k : A => x k.1) = a ∧ (fun k : B => x k.1) = b ∧
                (fun k : Z => x k.1) = z, P x) /
              (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x))

end WantedExt.Biology.BackdoorAdjustmentWanted
