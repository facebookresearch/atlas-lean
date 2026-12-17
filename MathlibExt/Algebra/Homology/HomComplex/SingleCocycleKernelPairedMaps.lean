/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.SingleCocycleKernel
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyClassMaps

/-!
**Paired source-complex and target-coefficient maps on single-target cycles.**

Let $\phi:L\to K$ be a map of integer cochain complexes and $g:X\to Y$
a coefficient map. The actual incoming differential kernels carry the paired
map $f\mapsto g\circ f\circ\phi_p$. It preserves the outgoing differential image, and
composes with source maps in contravariant order and coefficient maps in covariant order.

The single-target cocycle kernel equivalence intertwines this map with
the existing cocycle precomposition and postcomposition operations.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {K L M : CochainComplex C ℤ} {X Y Z : C}

/-- **The paired map on the incoming differential kernel.**

For $\phi:L\to K$, $g:X\to Y$ and $p',p\in\mathbb Z$, send
$f\in Z_{p',p}(K,X)$ to $g\circ f\circ\phi_p\in Z_{p',p}(L,Y)$,
where $Z_{p',p}(K,X)=\{f:K^p\to X\mid f\circ d_K^{p',p}=0\}$.
The incoming differential equation follows from the actual chain-map square of $\phi$.

Source: derived here.
-/
def singleTargetCyclePairedMap (φ : L ⟶ K) (g : X ⟶ Y) (p' p : ℤ) :
    singleTargetCycleSubgroup K X p' p →+ singleTargetCycleSubgroup L Y p' p where
  toFun f := ⟨(φ.f p ≫ f.1) ≫ g, by
    change L.d p' p ≫ ((φ.f p ≫ f.1) ≫ g) = 0
    calc
      _ = ((L.d p' p ≫ φ.f p) ≫ f.1) ≫ g := by simp only [Category.assoc]
      _ = ((φ.f p' ≫ K.d p' p) ≫ f.1) ≫ g := by rw [← φ.comm p' p]
      _ = 0 := by
        simpa only [Category.assoc, comp_zero, zero_comp] using
          congrArg (fun k : K.X p' ⟶ X => φ.f p' ≫ k ≫ g) f.2⟩
  map_zero' := Subtype.ext (by simp only [comp_zero, zero_comp])
  map_add' f h := Subtype.ext (by simp only [Preadditive.comp_add, Preadditive.add_comp])

/-- **Underlying component of the paired kernel map.**

For $f$ in the incoming kernel, the paired map has underlying morphism
$g\circ f\circ\phi_p$. Source precomposition and target postcomposition
retain their separate positions.

Source: derived here.
-/
theorem singleTargetCyclePairedMap_coe (φ : L ⟶ K) (g : X ⟶ Y) (p' p : ℤ)
    (f : singleTargetCycleSubgroup K X p' p) :
    (singleTargetCyclePairedMap φ g p' p f).1 = (φ.f p ≫ f.1) ≫ g := rfl

/-- **Identity paired kernel map.**

Identity source-complex and coefficient maps give the identity on
$Z_{p',p}(K,X)$ for all integer degrees $p',p$.

Source: derived here.
-/
theorem singleTargetCyclePairedMap_id (p' p : ℤ) :
    singleTargetCyclePairedMap (𝟙 K) (𝟙 X) p' p =
      AddMonoidHom.id (singleTargetCycleSubgroup K X p' p) := by
  apply AddMonoidHom.ext
  intro f
  apply Subtype.ext
  simp only [singleTargetCyclePairedMap_coe, HomologicalComplex.id_f,
    Category.id_comp, Category.comp_id, AddMonoidHom.id_apply]

/-- **Composition order of paired kernel maps.**

For $\phi:L\to K$, $\psi:M\to L$, $g:X\to Y$ and $h:Y\to Z$,
the successive paired maps compose to the pair $(\phi\circ\psi,h\circ g)$.
Thus source comparisons compose as $\psi\gg\phi$ and coefficients as $g\gg h$.

Source: derived here.
-/
theorem singleTargetCyclePairedMap_comp (φ : L ⟶ K) (ψ : M ⟶ L)
    (g : X ⟶ Y) (h : Y ⟶ Z) (p' p : ℤ) :
    (singleTargetCyclePairedMap ψ h p' p).comp (singleTargetCyclePairedMap φ g p' p) =
      singleTargetCyclePairedMap (ψ ≫ φ) (g ≫ h) p' p := by
  apply AddMonoidHom.ext
  intro f
  apply Subtype.ext
  simp only [AddMonoidHom.comp_apply, singleTargetCyclePairedMap_coe,
    HomologicalComplex.comp_f, Category.assoc]

/-- **Paired kernel maps preserve the outgoing differential image.**

For $\phi:L\to K$, $g:X\to Y$ and integer degrees $p,p''$, if
$f=h\circ d_K^{p,p''}$ then the paired kernel component is
$(g\circ h\circ\phi_{p''})\circ d_L^{p,p''}$. This is the actual image equation used by the class quotient.

Source: derived here.
-/
theorem singleTargetCyclePairedMap_boundary (φ : L ⟶ K) (g : X ⟶ Y)
    (p' p p'' : ℤ) (f : singleTargetCycleSubgroup K X p' p)
    (h : K.X p'' ⟶ X) (hf : K.d p p'' ≫ h = f.1) :
    L.d p p'' ≫ ((φ.f p'' ≫ h) ≫ g) =
      (singleTargetCyclePairedMap φ g p' p f).1 := by
  rw [singleTargetCyclePairedMap_coe, ← hf]
  calc
    _ = ((L.d p p'' ≫ φ.f p'') ≫ h) ≫ g := by simp only [Category.assoc]
    _ = ((φ.f p ≫ K.d p p'') ≫ h) ≫ g := by rw [← φ.comm p p'']
    _ = _ := by simp only [Category.assoc]

/-- **The single-target cocycle kernel equivalence respects both inputs.**

For $p+n=q$, $p'+1=p$, a single-target cocycle $z:K\to X[q]$,
$\phi:L\to K$ and $g:X\to Y$, the kernel image of
$(z\operatorname{.precomp}\phi)\operatorname{.postcomp}g[q]$
is the paired kernel map of the original kernel image.

Source: derived here.
-/
theorem singleTargetCocycleKernelAddEquiv_paired (φ : L ⟶ K) (g : X ⟶ Y)
    (p' p q n : ℤ) (h : p + n = q) (hp : p' + 1 = p)
    (z : Cocycle K ((singleFunctor C q).obj X) n) :
    singleTargetCocycleKernelAddEquiv L Y p' p q n h hp
      ((z.precomp φ).postcomp ((singleFunctor C q).map g)) =
      singleTargetCyclePairedMap φ g p' p
        (singleTargetCocycleKernelAddEquiv K X p' p q n h hp z) := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.toSingleMk_surjective z p h p' hp
  rw [← Cocycle.toSingleMk_precomp, ← Cocycle.toSingleMk_postcomp,
    singleTargetCocycleKernelAddEquiv_toSingleMk, singleTargetCocycleKernelAddEquiv_toSingleMk]
  rfl

/-- **A source comparison retains the original single-target kernel map.**

For $p+n=q$, $p'+1=p$ and $\phi:L\to K$, the kernel image of
$z\operatorname{.precomp}\phi$ is the paired kernel map with the identity coefficient map.

Source: derived here.
-/
theorem singleTargetCocycleKernelAddEquiv_precomp (φ : L ⟶ K)
    (p' p q n : ℤ) (h : p + n = q) (hp : p' + 1 = p)
    (z : Cocycle K ((singleFunctor C q).obj X) n) :
    singleTargetCocycleKernelAddEquiv L X p' p q n h hp (z.precomp φ) =
      singleTargetCyclePairedMap φ (𝟙 X) p' p
        (singleTargetCocycleKernelAddEquiv K X p' p q n h hp z) := by
  obtain ⟨f, hf, rfl⟩ := Cocycle.toSingleMk_surjective z p h p' hp
  rw [← Cocycle.toSingleMk_precomp, singleTargetCocycleKernelAddEquiv_toSingleMk,
    singleTargetCocycleKernelAddEquiv_toSingleMk]
  apply Subtype.ext
  simp only [singleTargetCyclePairedMap_coe, Category.comp_id]

end CochainComplex.HomComplex
