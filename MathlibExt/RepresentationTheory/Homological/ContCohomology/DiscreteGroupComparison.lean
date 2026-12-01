/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupCochains
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import all MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupCochains

/-!
# Continuous cohomology of a discrete group is group cohomology

Let `G` be a group with the discrete topology and `X` a topological representation of `G` over
a commutative ring `k` with a topology. Forgetting topologies, the complex of homogeneous cochains
`TopRep.homogeneousCochains X` is isomorphic to the complex of inhomogeneous cochains of the
underlying representation `X.toRep`, and so the continuous cohomology of `X` is the group
cohomology of `X.toRep`. This is the `TODO` "Show that it coincides with `groupCohomology` for
discrete groups" of `Mathlib.RepresentationTheory.Homological.ContCohomology.Basic`.

* `TopRep.homogeneousCochainsIso X`: the isomorphism of cochain complexes of `k`-modules, given in
  each degree by `TopRep.homogeneousCochainsLinearEquiv`.
* `ContinuousCohomology.discreteIso X n`: the isomorphism `Hⁿ_cts(G, X) ≅ Hⁿ(G, X)` of
  `k`-modules.
-/

public section

open CategoryTheory

namespace TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

private theorem evalAt_sub (X : TopRep.{u, u, u} k G) :
    ∀ (m : ℕ) (a b : resolutionX X m), evalAt X m (a - b) = evalAt X m a - evalAt X m b
  | 0, _, _ => rfl
  | m + 1, a, b => funext fun t => by
      change evalAt X m (a (t 0) - b (t 0)) (Fin.tail t) = _
      rw [evalAt_sub]
      rfl

-- The differential of the resolution under evaluation: for `c` in `C(G, …, C(G, X))` with
-- `n + 1` copies of `G`, `(d c) (t) = ∑ⱼ (-1)ʲ • c (t with coordinate j deleted)`.
private theorem evalAt_d (X : TopRep.{u, u, u} k G) :
    ∀ (n : ℕ) (f : resolution'X X n) (x : Fin (n + 2) → G),
      evalAt X (n + 2) ((d X (n + 1)).hom f) x =
        ∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) • evalAt X (n + 1) f fun i => x (j.succAbove i)
  | 0, f, x => by
      rw [hom_d_succ]
      change f (x 1) - f (x 0) = _
      rw [Fin.sum_univ_two]
      simp only [evalAt, Fin.val_zero, Fin.val_one, pow_zero, pow_one, Fin.zero_succAbove,
        Fin.one_succAbove_zero]
      change f (x 1) - f (x 0) = (1 : k) • f (x 1) + (-1 : k) • f (x 0)
      rw [one_smul k, neg_one_smul k, sub_eq_add_neg]
  | n + 1, f, x => by
      rw [hom_d_succ]
      simp only [ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
        ContRepresentation.coind₁Map_toFun]
      rw [evalAt_sub]
      change evalAt X (n + 2) f (Fin.tail x) -
          evalAt X (n + 2) ((d X (n + 1)).hom (f (x 0))) (Fin.tail x) = _
      rw [evalAt_d]
      have hhead :
          (-1 : k) ^ ((0 : Fin (n + 3)) : ℕ) •
              evalAt X (n + 2) f (fun i => x ((0 : Fin (n + 3)).succAbove i)) =
            evalAt X (n + 2) f (Fin.tail x) := by
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.zero_succAbove]
        rfl
      have hterm (j : Fin (n + 2)) :
          evalAt X (n + 2) f (fun i => x (j.succ.succAbove i)) =
            evalAt X (n + 1) (f (x 0)) (fun i => Fin.tail x (j.succAbove i)) := by
        change evalAt X (n + 1) (f (x (j.succ.succAbove 0)))
            (Fin.tail fun i => x (j.succ.succAbove i)) = _
        congr 1
        funext i
        exact congrArg x (Fin.succ_succAbove_succ j i)
      have hsum :
          -(∑ j : Fin (n + 2), (-1 : k) ^ (j : ℕ) •
              evalAt X (n + 1) (f (x 0)) (fun i => Fin.tail x (j.succAbove i))) =
            ∑ j : Fin (n + 2), (-1 : k) ^ (j.succ : ℕ) •
              evalAt X (n + 2) f (fun i => x (j.succ.succAbove i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hterm, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [hhead, ← hsum]
      exact sub_eq_add_neg _ _

variable [DiscreteTopology G]

-- The degreewise isomorphisms commute with the differentials.
private theorem homogeneousCochainsLinearEquiv_d (X : TopRep.{u, u, u} k G) (n : ℕ)
    (c : (homogeneousCochains X).X n) :
    homogeneousCochainsLinearEquiv X (n + 1) (((homogeneousCochains X).d n (n + 1)).hom c) =
      inhomogeneousCochains.d X.toRep n (homogeneousCochainsLinearEquiv X n c) := by
  funext g
  rw [show ∀ y : (homogeneousCochains X).X (n + 1), homogeneousCochainsLinearEquiv X (n + 1) y g =
      evalAt X (n + 2) y.1 (Fin.partialProd g) from fun _ => rfl,
    homogeneousCochains.d_apply, evalAt_d, Fin.sum_univ_succ, inhomogeneousCochains.d_hom_apply]
  congr 1
  · rw [Fin.val_zero, pow_zero, one_smul]
    change evalAt X (n + 1) c.1 (fun i => Fin.partialProd g (Fin.succAbove 0 i)) =
      X.ρ (g 0) (evalAt X (n + 1) c.1 (Fin.partialProd fun i => g i.succ))
    simp only [Fin.zero_succAbove, Fin.partialProd_succ']
    exact evalAt_mul_of_mem X c.2 (g 0) _
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ]
    change _ = (-1 : k) ^ ((j : ℕ) + 1) •
      evalAt X (n + 1) c.1 (Fin.partialProd (Fin.contractNth j (· * ·) g))
    rw [Fin.partialProd_contractNth]
    rfl

/-- For a group `G` with the discrete topology and a topological representation `X` of `G` over a
commutative ring `k` with a topology, the complex of homogeneous cochains of `X`, with the
topologies forgotten, is isomorphic to the complex of inhomogeneous cochains of the underlying
representation `X.toRep`. In degree `n` the isomorphism is
`TopRep.homogeneousCochainsLinearEquiv X n`. -/
noncomputable def homogeneousCochainsIso (X : TopRep.{u, u, u} k G) :
    ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (homogeneousCochains X) ≅
      groupCohomology.inhomogeneousCochains X.toRep :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (homogeneousCochainsLinearEquiv X n).toModuleIso) fun i j (h : i + 1 = j) => by
      subst h
      ext c : 2
      rw [groupCohomology.inhomogeneousCochains.d_def]
      exact (homogeneousCochainsLinearEquiv_d X i c).symm

end TopRep

namespace ContinuousCohomology

open TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

/-- **Continuous cohomology of a discrete group is group cohomology.** For a group `G` with the
discrete topology and a topological representation `X` of `G` over a commutative ring `k` with a
topology, the continuous cohomology `Hⁿ_cts(G, X)`, as a `k`-module, is isomorphic to the group
cohomology `Hⁿ(G, X)` of the underlying representation `X.toRep`. The isomorphism is induced by
`TopRep.homogeneousCochainsIso X`, as forgetting topologies preserves homology. This is the `TODO`
"Show that it coincides with `groupCohomology` for discrete groups" of Mathlib's
`Mathlib.RepresentationTheory.Homological.ContCohomology.Basic`. -/
noncomputable def discreteIso (X : TopRep.{u, u, u} k G) (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).obj (continuousCohomology n X) ≅
      groupCohomology X.toRep n :=
  (((homogeneousCochains X).sc n).mapHomologyIso (forget₂ (TopModuleCat k) (ModuleCat k))).symm ≪≫
    HomologicalComplex.homologyMapIso (homogeneousCochainsIso X) n

end ContinuousCohomology

end
