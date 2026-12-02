/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-!
# Finitely generated torsion-free modules over a Dedekind domain are projective

We prove `Module.projective_of_isDedekindDomain_of_isTorsionFree`: a finitely generated
torsion-free module over a Dedekind domain is projective. Torsion freeness is Mathlib's
`Module.IsTorsionFree`, which over a domain says that `r • m = 0` implies `r = 0` or `m = 0`
(`Module.isTorsionFree_iff_smul_eq_zero`).
-/

namespace Module

/-- **Finitely generated torsion-free modules over a Dedekind domain are projective.** Let $R$ be
a Dedekind domain and $M$ a finitely generated $R$-module that is torsion free
(`Module.IsTorsionFree`; over a domain this says that $r m = 0$ with $r \in R$ and $m \in M$
implies $r = 0$ or $m = 0$, by `Module.isTorsionFree_iff_smul_eq_zero`). Then $M$ is a projective
$R$-module.

The proof combines three results of Mathlib: $M$ is flat
(`Module.Flat.instOfIsDedekindDomainOfIsTorsionFree`), it is finitely presented because $R$ is
noetherian (`Module.finitePresentation_of_finite`), and a finitely presented flat module is
projective (`Module.Flat.projective_of_finitePresentation`).

F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, uses it
for the ring of integers $R = \mathcal{O}_K$ of a number field $K$ in §3.1 (p. 11 of
arXiv:0907.1458v2): a direct image that is "coherent … and torsion free, hence locally free". -/
theorem projective_of_isDedekindDomain_of_isTorsionFree (R M : Type*) [CommRing R]
    [IsDedekindDomain R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] : Module.Projective R M :=
  haveI := Module.finitePresentation_of_finite R M
  Module.Flat.projective_of_finitePresentation

end Module
