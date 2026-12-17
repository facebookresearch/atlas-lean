/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.SingleCocycleKernel
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
**Additive adjunction on single-target cocycles and their boundary images.**

Let $F:C\to D$ be additive and $F\dashv G$ in preadditive categories with
zero objects. For an integer cochain complex $K$ and an object $Y$ of $D$,
the adjunction identifies the single-target degree-$n$ cocycles
from $F(K)$ to $Y[q]$ with those from $K$ to $G(Y)[q]$.

The equivalence is obtained from the adjunction's Hom additive equivalence
on the sole degree $p$ with $p+n=q$. It preserves both the incoming differential
kernel and the outgoing differential image. No exactness of $F$ or $G$ is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) (K : CochainComplex C ℤ) (Y : D)

/-- **Adjunction preserves the incoming differential kernel.**

For $f:F(K^p)\to Y$ and $p',p\in\mathbb Z$, the equality
$f\circ F(d_K^{p',p})=0$ holds exactly when $\widehat f\circ d_K^{p',p}=0$,
where $\widehat f:K^p\to G(Y)$ is the adjoint map.

Source: derived here.
-/
theorem adjunction_singleTarget_cycle_iff (p' p : ℤ) (f : F.obj (K.X p) ⟶ Y) :
    F.map (K.d p' p) ≫ f = 0 ↔
      K.d p' p ≫ adj.homEquiv (K.X p) Y f = 0 := by
  constructor
  · intro hf
    have h := congrArg (adj.homEquiv (K.X p') Y) hf
    simpa only [adj.homEquiv_naturality_left, adj.homAddEquiv_zero] using h
  · intro hf
    have h := congrArg (adj.homEquiv (K.X p') Y).symm hf
    simpa only [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
      adj.homAddEquiv_symm_zero] using h

/-- **Kernel equivalence of an additive adjunction.**

For $p',p\in\mathbb Z$, the additive Hom adjunction restricts to the
incoming differential kernels $Z_{p',p}(F(K),Y)\simeq Z_{p',p}(K,G(Y))$.
The kernel maps are the original adjunction and its inverse.

Source: derived here.
-/
def adjunctionSingleTargetCycleKernelAddEquiv (p' p : ℤ) :
    singleTargetCycleSubgroup ((F.mapHomologicalComplex (.up ℤ)).obj K) Y p' p ≃+
      singleTargetCycleSubgroup K (G.obj Y) p' p where
  toFun f := ⟨adj.homEquiv (K.X p) Y f.1,
    (adjunction_singleTarget_cycle_iff adj K Y p' p f.1).1 f.2⟩
  invFun g := ⟨(adj.homEquiv (K.X p) Y).symm g.1,
    (adjunction_singleTarget_cycle_iff adj K Y p' p
      ((adj.homEquiv (K.X p) Y).symm g.1)).2 (by
        simpa only [Equiv.apply_symm_apply] using g.2)⟩
  left_inv f := Subtype.ext ((adj.homEquiv (K.X p) Y).symm_apply_apply f.1)
  right_inv g := Subtype.ext ((adj.homEquiv (K.X p) Y).apply_symm_apply g.1)
  map_add' f g := Subtype.ext (adj.homAddEquiv_add (K.X p) Y f.1 g.1)

/-- **The cycle-kernel equivalence reads the adjoint component.**

For $f$ in the incoming differential kernel of $F(K)$, the underlying map
of its image is exactly $\widehat f:K^p\to G(Y)$.

Source: derived here.
-/
theorem adjunctionSingleTargetCycleKernelAddEquiv_coe (p' p : ℤ)
    (f : singleTargetCycleSubgroup ((F.mapHomologicalComplex (.up ℤ)).obj K) Y p' p) :
    (adjunctionSingleTargetCycleKernelAddEquiv adj K Y p' p f).1 =
      adj.homEquiv (K.X p) Y f.1 := rfl

/-- **The inverse cycle-kernel equivalence reads the inverse adjoint.**

For $g$ in the incoming differential kernel of $K$ with target $G(Y)$,
the inverse image has component $\check g:F(K^p)\to Y$ under the inverse Hom adjunction.

Source: derived here.
-/
theorem adjunctionSingleTargetCycleKernelAddEquiv_symm_coe (p' p : ℤ)
    (g : singleTargetCycleSubgroup K (G.obj Y) p' p) :
    ((adjunctionSingleTargetCycleKernelAddEquiv adj K Y p' p).symm g).1 =
      (adj.homEquiv (K.X p) Y).symm g.1 := rfl

/-- **Single-target cocycle equivalence of an additive adjunction.**

For $p+n=q$ and $p'+1=p$, the Hom adjunction gives an additive equivalence
between degree-$n$ cocycles $F(K)\to Y[q]$ and $K\to G(Y)[q]$.
The construction uses their actual incoming differential kernels.

Source: derived here.
-/
def adjunctionSingleTargetCocycleAddEquiv (p' p q n : ℤ)
    (h : p + n = q) (hp : p' + 1 = p) :
    Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n ≃+
      Cocycle K ((singleFunctor C q).obj (G.obj Y)) n :=
  (singleTargetCocycleKernelAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K) Y
    p' p q n h hp).trans
      ((adjunctionSingleTargetCycleKernelAddEquiv adj K Y p' p).trans
        (singleTargetCocycleKernelAddEquiv K (G.obj Y) p' p q n h hp).symm)

/-- **The cocycle equivalence has the adjoint kernel component.**

For $p+n=q$, $p'+1=p$ and a degree-$n$ cocycle $z:F(K)\to Y[q]$,
the kernel component of its image is the adjoint of the original kernel component.

Source: derived here.
-/
theorem adjunctionSingleTargetCocycleAddEquiv_kernel
    (p' p q n : ℤ) (h : p + n = q) (hp : p' + 1 = p)
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n) :
    (singleTargetCocycleKernelAddEquiv K (G.obj Y) p' p q n h hp
      (adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp z)).1 =
      adj.homEquiv (K.X p) Y
        (singleTargetCocycleKernelAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
          Y p' p q n h hp z).1 := by
  simp only [adjunctionSingleTargetCocycleAddEquiv, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply, adjunctionSingleTargetCycleKernelAddEquiv_coe]

/-- **Adjoint of a constructed single-target cocycle.**

For $p+n=q$, $p'+1=p$ and $f:F(K^p)\to Y$ with $f\circ F(d_K^{p',p})=0$,
the cocycle equivalence sends its constructed cocycle to the constructed cocycle
of the adjoint map $\widehat f:K^p\to G(Y)$.

Source: derived here.
-/
theorem adjunctionSingleTargetCocycleAddEquiv_toSingleMk
    (p' p q n : ℤ) (h : p + n = q) (hp : p' + 1 = p)
    (f : F.obj (K.X p) ⟶ Y) (hf : F.map (K.d p' p) ≫ f = 0) :
    adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp
      (Cocycle.toSingleMk f h p' hp hf) =
      Cocycle.toSingleMk (adj.homEquiv (K.X p) Y f) h p' hp
        ((adjunction_singleTarget_cycle_iff adj K Y p' p f).1 hf) := by
  apply (singleTargetCocycleKernelAddEquiv K (G.obj Y) p' p q n h hp).injective
  apply Subtype.ext
  rw [adjunctionSingleTargetCocycleAddEquiv_kernel,
    singleTargetCocycleKernelAddEquiv_toSingleMk,
    singleTargetCocycleKernelAddEquiv_toSingleMk]

/-- **The adjunction preserves and reflects the outgoing differential image.**

For $f:F(K^p)\to Y$ and $p,p''\in\mathbb Z$, the equality
$g\circ F(d_K^{p,p''})=f$ is solvable for $g:F(K^{p''})\to Y$ exactly when
$g'\circ d_K^{p,p''}=\widehat f$ is solvable for $g':K^{p''}\to G(Y)$.

Source: derived here.
-/
theorem adjunction_singleTarget_boundary_iff (p p'' : ℤ) (f : F.obj (K.X p) ⟶ Y) :
    (∃ g : F.obj (K.X p'') ⟶ Y, F.map (K.d p p'') ≫ g = f) ↔
      ∃ g : K.X p'' ⟶ G.obj Y,
        K.d p p'' ≫ g = adj.homEquiv (K.X p) Y f := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨adj.homEquiv (K.X p'') Y g, ?_⟩
    simpa only [adj.homEquiv_naturality_left] using
      congrArg (adj.homEquiv (K.X p) Y) hg
  · rintro ⟨g, hg⟩
    refine ⟨(adj.homEquiv (K.X p'') Y).symm g, ?_⟩
    simpa only [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply] using
      congrArg (adj.homEquiv (K.X p) Y).symm hg

/-- **Cocycle coboundaries are preserved and reflected.**

For $p+n=q$, $p'+1=p$ and $p+1=p''$, the single-target cocycle equivalence
sends a coboundary to a coboundary and reflects that condition. It therefore
identifies the actual quotient groups of cohomology classes.

Source: derived here.
-/
theorem adjunctionSingleTargetCocycleAddEquiv_mem_coboundaries_iff
    (p' p p'' q n : ℤ) (h : p + n = q) (hp : p' + 1 = p) (hp'' : p + 1 = p'')
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n) :
    z ∈ coboundaries ((F.mapHomologicalComplex (.up ℤ)).obj K) ((singleFunctor D q).obj Y) n ↔
      adjunctionSingleTargetCocycleAddEquiv adj K Y p' p q n h hp z ∈
        coboundaries K ((singleFunctor C q).obj (G.obj Y)) n := by
  rw [singleTargetCocycleKernelAddEquiv_mem_coboundaries_iff
      ((F.mapHomologicalComplex (.up ℤ)).obj K) Y p' p p'' q n h hp hp'',
    singleTargetCocycleKernelAddEquiv_mem_coboundaries_iff K (G.obj Y) p' p p'' q n h hp hp'',
    adjunctionSingleTargetCocycleAddEquiv_kernel]
  exact adjunction_singleTarget_boundary_iff adj K Y p p'' _

end CochainComplex.HomComplex
