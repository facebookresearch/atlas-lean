/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
**Single-target cocycles as the kernel of precomposition.**

Let $K$ be an integer cochain complex in a preadditive category with a zero object,
and let $X$ be an object. For $p+n=q$ and $p'+1=p$, a degree-$n$ cocycle
from $K$ to the single complex $X[q]$ is exactly a map $f:K^p\to X$ with
$f\circ d_K^{p',p}=0$. The additive equivalence uses the existing single-cochain
constructor and its cocycle surjectivity theorem.

Under this equivalence a class is a coboundary precisely when
$f=g\circ d_K^{p,p''}$ for some $g:K^{p''}\to X$, where $p+1=p''$.
The equivalence retains the integer degrees and the single-cochain differential convention.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (K : CochainComplex C ℤ) (X : C)

/-- **The kernel of the incoming Hom differential.**

For $p',p\in\mathbb Z$, let $Z_{p',p}(K,X)$ be the kernel of the additive map
$\operatorname{Hom}(K^p,X)\to\operatorname{Hom}(K^{p'},X)$, $f\mapsto f\circ d_K^{p',p}$.
It is the kernel subgroup of the existing composition homomorphism.

Source: derived here.
-/
def singleTargetCycleSubgroup (p' p : ℤ) : AddSubgroup (K.X p ⟶ X) :=
  (Preadditive.leftComp X (K.d p' p)).ker

/-- **Membership in the single-target cycle subgroup.**

For $f:K^p\to X$, membership in $Z_{p',p}(K,X)$ is exactly $f\circ d_K^{p',p}=0$.

Source: derived here.
-/
theorem mem_singleTargetCycleSubgroup (p' p : ℤ) (f : K.X p ⟶ X) :
    f ∈ singleTargetCycleSubgroup K X p' p ↔ K.d p' p ≫ f = 0 := Iff.rfl

/-- **Cocycle constructor on the incoming differential kernel.**

For $p+n=q$ and $p'+1=p$, a map $f$ in $Z_{p',p}(K,X)$ defines the
degree-$n$ single-target cocycle with sole component $f:K^p\to X$.
The constructor is additive and uses the existing single-cocycle constructor.

Source: derived here.
-/
def singleTargetCycleToCocycle (p' p q n : ℤ) (h : p + n = q) (hp : p' + 1 = p) :
    singleTargetCycleSubgroup K X p' p →+
      Cocycle K ((singleFunctor C q).obj X) n where
  toFun f := Cocycle.toSingleMk f.1 h p' hp f.2
  map_zero' := Cocycle.toSingleMk_zero X K h p' hp
  map_add' f g := Cocycle.toSingleMk_add f.1 g.1 h p' hp f.2 g.2

/-- **Injectivity of the kernel-to-cocycle constructor.**

For $p+n=q$ and $p'+1=p$, equality of the constructed single-target cocycles
implies equality of their sole maps in $Z_{p',p}(K,X)$.

Source: derived here.
-/
theorem singleTargetCycleToCocycle_injective (p' p q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) :
    Function.Injective (singleTargetCycleToCocycle K X p' p q n h hp) := by
  intro f g he
  apply Subtype.ext
  have hc := congrArg (fun z : Cocycle K ((singleFunctor C q).obj X) n => z.1) he
  change Cochain.toSingleMk f.1 h = Cochain.toSingleMk g.1 h at hc
  have hv := congrArg (Cochain.toSingleEquiv h) hc
  simpa only [Cochain.toSingleEquiv_toSingleMk] using hv

/-- **Surjectivity of the kernel-to-cocycle constructor.**

For $p+n=q$ and $p'+1=p$, every degree-$n$ cocycle from $K$ to $X[q]$
is the single-target cocycle of a map in $Z_{p',p}(K,X)$.

Source: derived here.
-/
theorem singleTargetCycleToCocycle_surjective (p' p q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) :
    Function.Surjective (singleTargetCycleToCocycle K X p' p q n h hp) := by
  intro z
  obtain ⟨f, hf, hz⟩ := Cocycle.toSingleMk_surjective z p h p' hp
  exact ⟨⟨f, hf⟩, hz⟩

/-- **Additive kernel description of all single-target cocycles.**

For $p+n=q$ and $p'+1=p$, the degree-$n$ cocycles from $K$ to $X[q]$
are additively equivalent to $Z_{p',p}(K,X)$, the kernel of precomposition by
$d_K^{p',p}$. No bound on $K$ or exactness property of a functor is required.

Source: derived here.
-/
def singleTargetCocycleKernelAddEquiv (p' p q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) :
    Cocycle K ((singleFunctor C q).obj X) n ≃+ singleTargetCycleSubgroup K X p' p :=
  (AddEquiv.ofBijective (singleTargetCycleToCocycle K X p' p q n h hp)
    ⟨singleTargetCycleToCocycle_injective K X p' p q n h hp,
      singleTargetCycleToCocycle_surjective K X p' p q n h hp⟩).symm

/-- **The kernel equivalence reads the original component of a constructed cocycle.**

For $p+n=q$, $p'+1=p$ and $f:K^p\to X$ with $f\circ d_K^{p',p}=0$,
the single-target cocycle corresponds to precisely $f$ in $Z_{p',p}(K,X)$.

Source: derived here.
-/
theorem singleTargetCocycleKernelAddEquiv_toSingleMk
    (p' p q n : ℤ) (h : p + n = q) (hp : p' + 1 = p)
    (f : K.X p ⟶ X) (hf : K.d p' p ≫ f = 0) :
    singleTargetCocycleKernelAddEquiv K X p' p q n h hp
      (Cocycle.toSingleMk f h p' hp hf) = ⟨f, hf⟩ := by
  exact (AddEquiv.ofBijective (singleTargetCycleToCocycle K X p' p q n h hp)
    ⟨singleTargetCycleToCocycle_injective K X p' p q n h hp,
      singleTargetCycleToCocycle_surjective K X p' p q n h hp⟩).symm_apply_apply ⟨f, hf⟩

/-- **Reading an arbitrary single-target cocycle.**

For $p+n=q$ and $p'+1=p$, the underlying map of the kernel image of a
single-target cocycle is its component under the existing single-cochain equivalence.

Source: derived here.
-/
theorem singleTargetCocycleKernelAddEquiv_coe
    (p' p q n : ℤ) (h : p + n = q) (hp : p' + 1 = p)
    (z : Cocycle K ((singleFunctor C q).obj X) n) :
    (singleTargetCocycleKernelAddEquiv K X p' p q n h hp z).1 =
      Cochain.toSingleEquiv h z.1 := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.toSingleMk_surjective z p h p' hp
  rw [singleTargetCocycleKernelAddEquiv_toSingleMk]
  exact (Cochain.toSingleEquiv_toSingleMk f h).symm

/-- **Coboundaries retain the outgoing differential image.**

For $p+n=q$, $p'+1=p$ and $p+1=p''$, a single-target cocycle $z$ is a
coboundary exactly when its kernel component is $g\circ d_K^{p,p''}$ for some
$g:K^{p''}\to X$. The statement uses the single-cocycle coboundary formula,
including its original differential signs.

Source: derived here.
-/
theorem singleTargetCocycleKernelAddEquiv_mem_coboundaries_iff
    (p' p p'' q n : ℤ) (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'')
    (z : Cocycle K ((singleFunctor C q).obj X) n) :
    z ∈ coboundaries K ((singleFunctor C q).obj X) n ↔
      ∃ g : K.X p'' ⟶ X,
        K.d p p'' ≫ g = (singleTargetCocycleKernelAddEquiv K X p' p q n h hp z).1 := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.toSingleMk_surjective z p h p' hp
  rw [singleTargetCocycleKernelAddEquiv_toSingleMk]
  exact Cocycle.toSingleMk_mem_coboundaries_iff f h p' hp hf p'' hp''

end CochainComplex.HomComplex
