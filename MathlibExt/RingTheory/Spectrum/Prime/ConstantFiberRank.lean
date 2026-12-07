/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from
`ZInQKernel/Contrib/OneProof/Ms7Mx/R16/ConstantFiberRank.lean`
(https://github.com/Deicyde/diophantine-z-q), compared with the source file at commit
`1df362a2961e9a968da731afa3e1d88fff1aa70d`. Copyright 2026 the contributors to
Deicyde/diophantine-z-q. Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Authors: Jack McCarthy

Changes from the source file:
* `free_of_finrank_fiber_eq` is renamed `Module.free_of_isReduced_of_finrank_fiber_eq`, with its
  statement and proof unchanged.
* `free_localization_of_finrank_fiber` is renamed
  `Module.free_localization_of_isReduced_of_finrank_fiber_eq` and generalized: instead of one
  fibre dimension `r` at every prime of `R`, it asks only that each prime contained in `p` have
  the fibre dimension of `p`. Its proof adds the inclusion of such a prime in `p`.
* `projective_of_finrank_fiber` is renamed
  `Module.projective_of_isReduced_of_finrank_fiber_constant`, and its hypothesis
  `IsNoetherianRing R` is removed: finite presentation now comes from flatness and constant rank,
  through `Module.FinitePresentation.of_finite_of_flat_of_rankAtStalk_constant`, instead of from
  `Module.finitePresentation_of_finite`.
* `finrank_fiber_localization` and `finrank_closedFiber_localization` keep their statements and
  proofs and become private; the docstring of the second now says that the two fibre dimensions
  agree.
* The declarations move from the namespace `ZInQKernel.OneProof.R16.ConstantFiberRank` to
  `Module`, and `import Mathlib` is replaced by narrower imports in the module system. The module
  documentation keeps the source's sketch of the local proof; the rest of the module and
  declaration documentation is rewritten to state every hypothesis, with references.
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalProperties.Invertible
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Finite modules of constant fibre rank over a reduced ring are projective

Let `R` be a reduced commutative ring and `M` a finitely generated `R`-module. The fibre of `M` at
a prime `p` of `R` is the vector space `κ(p) ⊗[R] M` over the residue field `κ(p)`
(`Ideal.Fiber`). If the dimension of this fibre is one number `r` at every prime of `R`, then `M`
is projective. The ring `R` is not assumed to be Noetherian.

## Main results

* `Module.free_of_isReduced_of_finrank_fiber_eq`: over a reduced local ring, a finitely generated
  module whose fibre at every prime has the dimension of its closed fibre is free.
* `Module.free_localization_of_isReduced_of_finrank_fiber_eq`: over a reduced ring, if every prime
  contained in a prime `p` has the fibre dimension of `p`, then the localization `R_p ⊗[R] M` of a
  finitely generated module `M` is free over `R_p`.
* `Module.projective_of_isReduced_of_finrank_fiber_constant`: over a reduced ring, a finitely
  generated module with the same fibre dimension at every prime is projective.

## Implementation notes

The local case carries the content. Over a reduced local ring `A`, lift a basis of the closed
fibre to a surjection `g : Aʳ → N`. At every prime `Q`, the base change of `g` to `κ(Q)` is a
surjection between `κ(Q)`-vector spaces of the same dimension `r`, hence injective; so every
coordinate of an element of the kernel of `g` lies in `Q`. It therefore lies in the nilradical,
which is zero.

For the global statement, the fibres of `R_p ⊗[R] M` are the fibres of `M` at the primes
contained in `p`, so `R_p ⊗[R] M` is free by the local case. Hence `M` is flat, its rank at every
stalk is its fibre dimension `r`, and
`Module.FinitePresentation.of_finite_of_flat_of_rankAtStalk_constant` makes it finitely
presented; a finitely presented module that is free at every prime is projective
(`Module.freeLocus_eq_univ_iff`).

Only a constant fibre dimension is treated. [Stacks, Tag 0FWG] shows that a finitely generated
module over a reduced ring whose fibre dimension is only locally constant on `Spec R` is
projective too; that statement is not proved here, although
`Module.free_localization_of_isReduced_of_finrank_fiber_eq` already gives free stalks under its
hypothesis.

## References

* The Stacks Project, Lemma 10.78.3, [Tag 0FWG](https://stacks.math.columbia.edu/tag/0FWG).
* The Stacks Project, Lemma 10.78.2, [Tag 00NX](https://stacks.math.columbia.edu/tag/00NX).
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Chapter II, Exercise 5.8(c).
-/

@[expose] public section

open TensorProduct

namespace Module

section Local

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsReduced A]
  {N : Type*} [AddCommGroup N] [Module A N] [Module.Finite A N]

/-- **Local case.** Let `A` be a reduced local ring, not necessarily Noetherian, and `N` a finitely
generated `A`-module. If at every prime `Q` of `A` the fibre `κ(Q) ⊗[A] N` has the dimension of
the closed fibre `κ ⊗[A] N` over the residue field `κ` of `A`, that is, if the fibre dimension is
constant on `Spec A`, then `N` is free. -/
theorem free_of_isReduced_of_finrank_fiber_eq
    (h : ∀ (Q : Ideal A) [Q.IsPrime], Module.finrank Q.ResidueField (Q.ResidueField ⊗[A] N) =
      Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] N)) :
    Module.Free A N := by
  set k := IsLocalRing.ResidueField A
  set r := Module.finrank k (k ⊗[A] N)
  let b : Module.Basis (Fin r) k (k ⊗[A] N) := Module.finBasis k (k ⊗[A] N)
  have hlift : ∀ i, ∃ n : N, (1 : k) ⊗ₜ[A] n = b i := fun i =>
    TensorProduct.mk_surjective A N k IsLocalRing.residue_surjective (b i)
  choose f hf using hlift
  have hspan : Submodule.span A (Set.range f) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis f b hf
  let g : (Fin r → A) →ₗ[A] N := Fintype.linearCombination A f
  have hsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan]
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    funext i
    have hmem : ∀ (Q : Ideal A), Q.IsPrime → v i ∈ Q := by
      intro Q hQ
      set K := Q.ResidueField
      let gK : K ⊗[A] (Fin r → A) →ₗ[K] K ⊗[A] N := LinearMap.baseChange K g
      have hgKs : Function.Surjective gK := LinearMap.lTensor_surjective K hsurj
      have hdim : Module.finrank K (K ⊗[A] (Fin r → A)) = Module.finrank K (K ⊗[A] N) := by
        rw [Module.finrank_baseChange, Module.finrank_fin_fun, h Q]
      have hgKi : Function.Injective gK :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hgKs
      have h0 : gK ((1 : K) ⊗ₜ[A] v) = 0 := by
        simp only [gK, LinearMap.baseChange_tmul, LinearMap.mem_ker.1 hv, TensorProduct.tmul_zero]
      have h1 : (1 : K) ⊗ₜ[A] v = 0 := hgKi (h0.trans (map_zero gK).symm)
      have h2 := congrArg (fun x => TensorProduct.piScalarRight A K K (Fin r) x i) h1
      simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, map_zero,
        Pi.zero_apply] at h2
      rw [Algebra.smul_def, mul_one] at h2
      exact Ideal.algebraMap_residueField_eq_zero.1 h2
    have hnil : v i ∈ nilradical A := by
      rw [nilradical_eq_sInf]
      exact Submodule.mem_sInf.2 fun Q hQ => hmem Q hQ
    rw [nilradical_eq_zero] at hnil
    exact hnil
  exact Module.Free.of_equiv (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩)

end Local

section Global

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The fibre of `R_p ⊗_R M` at a prime `Q` of `R_p` has the dimension of the fibre of `M` at the
prime `q` of `R` below `Q`. -/
private theorem finrank_fiber_localization (p : Ideal R) [p.IsPrime]
    (Q : Ideal (Localization.AtPrime p)) [Q.IsPrime] :
    Module.finrank Q.ResidueField (Q.ResidueField ⊗[Localization.AtPrime p]
        (Localization.AtPrime p ⊗[R] M)) =
      Module.finrank (Q.comap (algebraMap R (Localization.AtPrime p))).ResidueField
        ((Q.comap (algebraMap R (Localization.AtPrime p))).ResidueField ⊗[R] M) := by
  set q := Q.comap (algebraMap R (Localization.AtPrime p))
  let φ : q.ResidueField →ₐ[R] Q.ResidueField :=
    Ideal.ResidueField.mapₐ q Q (Algebra.ofId R (Localization.AtPrime p)) rfl
  let _ : Algebra q.ResidueField Q.ResidueField := φ.toRingHom.toAlgebra
  have : IsScalarTower R q.ResidueField Q.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have e1 := TensorProduct.AlgebraTensorModule.cancelBaseChange R (Localization.AtPrime p)
    Q.ResidueField Q.ResidueField M
  have e2 := TensorProduct.AlgebraTensorModule.cancelBaseChange R q.ResidueField
    Q.ResidueField Q.ResidueField M
  rw [e1.finrank_eq, ← e2.finrank_eq, Module.finrank_baseChange]

/-- The closed fibre of `R_p ⊗_R M` has the dimension of the fibre of `M` at `p`. -/
private theorem finrank_closedFiber_localization (p : Ideal R) [p.IsPrime] :
    Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime p))
        (IsLocalRing.ResidueField (Localization.AtPrime p) ⊗[Localization.AtPrime p]
          (Localization.AtPrime p ⊗[R] M)) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[R] M) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Localization.AtPrime p)
    (IsLocalRing.ResidueField (Localization.AtPrime p))
    (IsLocalRing.ResidueField (Localization.AtPrime p)) M).finrank_eq

variable [IsReduced R] [Module.Finite R M]

/-- **Free stalks.** Let `R` be a reduced ring, not necessarily Noetherian, `M` a finitely
generated `R`-module and `p` a prime of `R`. If every prime `q ≤ p` of `R` has the fibre
dimension `dim_{κ(q)} κ(q) ⊗[R] M` of `p`, then `R_p ⊗[R] M` is free over `R_p`.

Remark (not part of the statement): this hypothesis holds when the fibre dimension is constant on
`Spec R`, and also when it is only locally constant, since an open subset of `Spec R` that
contains `p` contains every prime `q ≤ p`. -/
theorem free_localization_of_isReduced_of_finrank_fiber_eq (p : Ideal R) [p.IsPrime]
    (h : ∀ (q : Ideal R) [q.IsPrime], q ≤ p →
      Module.finrank q.ResidueField (q.Fiber M) = Module.finrank p.ResidueField (p.Fiber M)) :
    Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] M) := by
  refine free_of_isReduced_of_finrank_fiber_eq fun Q hQ => ?_
  rw [finrank_fiber_localization, finrank_closedFiber_localization]
  refine h _ fun x hx => ?_
  by_contra hxp
  exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q (Ideal.mem_comap.1 hx)
    (IsLocalization.map_units (Localization.AtPrime p) (⟨x, hxp⟩ : p.primeCompl)))

/-- **Finite modules of constant fibre rank over a reduced ring are projective.** Let `R` be a
reduced ring and `M` a finitely generated `R`-module such that `dim_{κ(p)} κ(p) ⊗[R] M = r` for
every prime `p` of `R`, with the same `r` at every prime: the fibre dimension is constant on
`Spec R`, not merely locally constant. Then `M` is projective. The ring `R` need not be
Noetherian; for `R` Noetherian this is the affine case of [Hartshorne, Exercise II.5.8(c)], and
in general it is the constant-rank case of [Stacks, Tag 0FWG]. -/
@[stacks 0FWG "The case of a constant fibre dimension."]
theorem projective_of_isReduced_of_finrank_fiber_constant (r : ℕ)
    (h : ∀ (p : Ideal R) [p.IsPrime], Module.finrank p.ResidueField (p.Fiber M) = r) :
    Module.Projective R M := by
  have hfree : ∀ x : PrimeSpectrum R, x ∈ Module.freeLocus R M := fun x => by
    rw [Module.mem_freeLocus_iff_tensor x (Localization.AtPrime x.asIdeal)]
    exact free_localization_of_isReduced_of_finrank_fiber_eq x.asIdeal
      fun q _ _ => (h q).trans (h x.asIdeal).symm
  have : Module.Flat R M := by
    refine Module.flat_of_localized_maximal M fun P _ => ?_
    have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
      Module.mem_freeLocus.1 (hfree ⟨P, inferInstance⟩)
    exact Module.Flat.trans R (Localization.AtPrime P) (LocalizedModule P.primeCompl M)
  have : Module.FinitePresentation R M :=
    Module.FinitePresentation.of_finite_of_flat_of_rankAtStalk_constant r fun P _ =>
      (Ideal.finrank_fiber_eq_rankAtStalk P).symm.trans (h P)
  exact Module.freeLocus_eq_univ_iff.1 (Set.eq_univ_of_forall hfree)

end Global

end Module
