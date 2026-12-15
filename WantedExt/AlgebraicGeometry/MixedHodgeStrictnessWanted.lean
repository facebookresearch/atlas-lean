/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.MixedHodgeCategory
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! # Deligne's strictness theorem for rational mixed Hodge structures -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExt.Geometry.RationalHodgeStructures.RationalMHS

-- The rectangle strictly below both coordinates is finer than the whole lower weight step.
def lowerRectangle (A : RationalMHS) (I : ℤ × ℤ → Submodule ℂ A.cmp.complexSpace)
    (p q : ℤ) : Submodule ℂ A.cmp.complexSpace :=
  ⨆ (rs : ℤ × ℤ) (_ : rs.1 < p ∧ rs.2 < q), I rs

-- The source's canonical splitting requires the sharper conjugation congruence.
def IsDeligneBigrading (A : RationalMHS) (I : ℤ × ℤ → Submodule ℂ A.cmp.complexSpace) : Prop :=
  IsHodgeBigrading A.cmp A.hodge.W A.hodge.F I ∧
  (⨆ pq, I pq) = ⊤ ∧
  ∀ p q, I (p, q) ⊔ lowerRectangle A I p q =
    (I (q, p)).map A.cmp.conjugation.toLinearMap ⊔ lowerRectangle A I p q

-- The chosen kernels and cokernels are the underlying linear ones, with their actual filtrations.
def HasInducedKernelAndQuotientCokernel (h : Abelian RationalMHS) : Prop :=
  letI := h
  ∀ {A B : RationalMHS} (f : A ⟶ B),
    let i : kernel f ⟶ A := kernel.ι f
    let q : B ⟶ cokernel f := cokernel.π f
    Function.Injective i.rationalMap ∧
    LinearMap.range i.rationalMap = LinearMap.ker f.rationalMap ∧
    Function.Injective i.complexMap ∧
    LinearMap.range i.complexMap = LinearMap.ker f.complexMap ∧
    Function.Surjective q.rationalMap ∧
    LinearMap.ker q.rationalMap = LinearMap.range f.rationalMap ∧
    Function.Surjective q.complexMap ∧
    LinearMap.ker q.complexMap = LinearMap.range f.complexMap ∧
    (∀ m, (kernel f).hodge.W m = (A.hodge.W m).comap i.rationalMap) ∧
    (∀ p, (kernel f).hodge.F p = (A.hodge.F p).comap i.complexMap) ∧
    (∀ m, (cokernel f).hodge.W m = (B.hodge.W m).map q.rationalMap) ∧
    (∀ p, (cokernel f).hodge.F p = (B.hodge.F p).map q.complexMap)

-- These are the exactness properties of the actual quotient functors, not of arbitrary maps.
def GradedFunctorsExact : Prop :=
  (∀ m, PreservesFiniteLimits (grWeight m) ∧ PreservesFiniteColimits (grWeight m)) ∧
  (∀ p, PreservesFiniteLimits (grHodge p) ∧ PreservesFiniteColimits (grHodge p)) ∧
  (∀ p m, PreservesFiniteLimits (grHodgeWeight p m) ∧ PreservesFiniteColimits (grHodgeWeight p m))

/-- **Strictness of morphisms of mixed Hodge structures.** A rational mixed Hodge structure
has a unique Deligne bigrading of its complexification. The sums of its summands of total
weight at most $m$ and of first index at least $p$ recover the weight step $W_m$ over the
complex numbers and the Hodge step $F^p$, respectively. Conjugating the $(q,p)$ summand
recovers the $(p,q)$ summand modulo summands whose two indices are strictly smaller.
Every mixed Hodge morphism preserves the corresponding canonical summands.

If $f$ denotes the rational morphism and $f_{\mathbb C}$ its complexification, then for
all integers $m,p$,
$$f(W_m)=\operatorname{im}(f)\cap W'_m,\qquad
f_{\mathbb C}(F^p)=\operatorname{im}(f_{\mathbb C})\cap F'^p.$$
Also $f_{\mathbb C}(W_{m,\mathbb C}\cap F^p)$ equals the intersection of
$\operatorname{im}(f_{\mathbb C})$ with $W'_{m,\mathbb C}$ and $F'^p$.

The category of rational mixed Hodge structures is abelian. Its linear kernels carry
induced filtrations and its linear cokernels carry quotient filtrations. The functors
to the underlying vector spaces of the graded quotients $\mathrm{Gr}^W_m$,
$\mathrm{Gr}_F^p$, and $\mathrm{Gr}_F^p\mathrm{Gr}^W_m$ are exact.

Source: [P. Deligne, *Théorie de Hodge, II* (Theorem 1.2.10 and Lemma 1.2.11, pp. 12–13;
Theorem 2.3.5 and its rational variant (2.3.8), pp. 30–31)][deligne1971hodge].

Source: [B. Bakker, Y. Brunebarbe, B. Klingler and J. Tsimerman, *Definability of mixed period
maps* (Lemma 3.4, manuscript p. 5, for the lower-index rectangle and
functoriality)][bakker2023mixed]. -/
public theorem_wanted deligne_strictness :
    (∃ I : (A : RationalMHS) → ℤ × ℤ → Submodule ℂ A.cmp.complexSpace,
      (∀ A, IsDeligneBigrading A (I A)) ∧
      (∀ A J, IsDeligneBigrading A J → J = I A) ∧
      ∀ (A B : RationalMHS) (f : A ⟶ B) (pq : ℤ × ℤ),
        (I A pq).map f.complexMap ≤ I B pq) ∧
    (∀ (A B : RationalMHS) (f : A ⟶ B),
      (∀ m, (A.hodge.W m).map f.rationalMap = LinearMap.range f.rationalMap ⊓ B.hodge.W m) ∧
      (∀ p, (A.hodge.F p).map f.complexMap = LinearMap.range f.complexMap ⊓ B.hodge.F p) ∧
      ∀ m p, (A.weightComplex m ⊓ A.hodge.F p).map f.complexMap =
        LinearMap.range f.complexMap ⊓ B.weightComplex m ⊓ B.hodge.F p) ∧
    ∃ h : Abelian RationalMHS,
      HasInducedKernelAndQuotientCokernel h ∧ GradedFunctorsExact

end MathlibExt.Geometry.RationalHodgeStructures.RationalMHS
