/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalTailColumnReader
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingHomologyImage

/-!
# The actual adjacent band retracts to the shifted homology image of its original row

Let $M$ be the original product-total bicomplex in $D^{\mathrm{op}}$ and let
$p\in\mathbb N$. The adjacent band $[p,p+1)$ is the original horizontal row
$K_p=(M^{\mathrm{flip},p})^{\mathrm{unop}}$, shifted by $-p$ with phase
$(-1)^{p(n-p)}$ in total degree $n$. A splitting of this actual $K_p$ supplies the
native projector $1-(dh+hd)$ and its homology image $L_p$.

The native homotopy equivalence $K_p\simeq L_p$ is shifted by its actual signed
homotopies and composed with the original band isomorphism. The result is a
homotopy equivalence of the entire band with $L_p[-p]$, whose differential is zero.
Its coefficient transport requires additive functors and preserves arbitrary
coefficient natural transformations.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

universe uD vD uE vE

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (M : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r)) (p : ℕ)
  (s : Splitting (productTotalOriginalColumn M p))

/-- **The original adjacent band has an earned homology-image deformation retract.**
For abelian $D$, the given $M$, its negative-resolution zero cells, $p\in\mathbb N$
and a splitting $s$ of the actual row $K_p=(M^{\mathrm{flip},p})^{\mathrm{unop}}$,
let $L_p=\operatorname{im}(1-(dh_s+ h_s d))$ be the native normalized projector image.
There is a homotopy equivalence of the original complexes
$$\operatorname{Band}_{[p,p+1)}(M)\simeq L_p[-p].$$
Its forward map is the original signed band reader followed by the shifted image
projection; its inverse is the shifted image inclusion followed by the band inverse.

Source: derived here. -/
def productTotalNativeBandHomologyImageEquiv :
    HomotopyEquiv (productTotalNativeBand M hneg p (p + 1))
      ((s.homologyImageModel)⟦-(p : ℤ)⟧) := by
  let e := s.homologyImageEquiv
  let t : HomotopyEquiv ((productTotalOriginalColumn M p)⟦-(p : ℤ)⟧)
      ((s.homologyImageModel)⟦-(p : ℤ)⟧) :=
    { hom := e.hom⟦-(p : ℤ)⟧'
      inv := e.inv⟦-(p : ℤ)⟧'
      homotopyHomInvId := by
        simpa only [Functor.map_comp, Functor.map_id] using
          e.homotopyHomInvId.shift (-(p : ℤ))
      homotopyInvHomId := by
        simpa only [Functor.map_comp, Functor.map_id] using
          e.homotopyInvHomId.shift (-(p : ℤ)) }
  exact (HomotopyEquiv.ofIso (productTotalNativeBandColumnShiftIso M hneg p)).trans t

/-- **The retract reader retains the original integer phase.**
For the same $D,M,p,s$ and $n\in\mathbb Z$, the degree-$n$ forward map is
$$(-1)^{p(n-p)}\theta_{p,n}\,\pi_s[-p]_n,$$
where $\theta_{p,n}$ is the existing band-to-row component and $\pi_s$ is the
native image projection. The phase is attached to the original band component.

Source: derived here. -/
theorem productTotalNativeBandHomologyImageEquiv_hom_f (n : ℤ) :
    (productTotalNativeBandHomologyImageEquiv M hneg p s).hom.f n =
      (((p : ℤ) * (n - (p : ℤ))).negOnePow •
          (productTotalBandColumnComponentIso M hneg p n).hom) ≫
        ((s.homologyImageEquiv).hom⟦-(p : ℤ)⟧').f n := by
  change (productTotalNativeBandColumnShiftIso M hneg p).hom.f n ≫
      ((s.homologyImageEquiv).hom⟦-(p : ℤ)⟧').f n = _
  rw [productTotalNativeBandColumnShiftIso_hom_f]

/-- **The actual retract target has zero differential in every degree.**
For the same $D,M,p,s$ and $i,j\in\mathbb Z$, the native image model satisfies
$$d_{L_p[-p]}^{i,j}=0.$$
This is the actual image of the normalized row projector with its native shift.

Source: derived here. -/
theorem productTotalNativeBandHomologyImage_d (i j : ℤ) :
    ((s.homologyImageModel)⟦-(p : ℤ)⟧).d i j = 0 := by
  rw [CochainComplex.shiftFunctor_obj_d', Splitting.homologyImageModel_d, smul_zero]

/-- **The original band differential is killed by the retract reader.**
For the same $D,M,p,s$ and $i,j\in\mathbb Z$, let $r$ be the actual forward
deformation-retract map. Its chain-map law and the zero target differential give
$$d_{\operatorname{Band}}^{i,j}r_j=0.$$

Source: derived here. -/
theorem productTotalNativeBandHomologyImage_reader_d (i j : ℤ) :
    (productTotalNativeBand M hneg p (p + 1)).d i j ≫
        (productTotalNativeBandHomologyImageEquiv M hneg p s).hom.f j = 0 := by
  rw [← (productTotalNativeBandHomologyImageEquiv M hneg p s).hom.comm i j,
    productTotalNativeBandHomologyImage_d, CategoryTheory.Limits.comp_zero]

section Coefficients

variable {E : Type uE} [Category.{vE} E] [Abelian E]

/-- **Additive coefficients retain the entire earned band retract in homology.**
For the same $D,M,p,s$, abelian $E$, additive $F:D\to E$ and $n\in\mathbb Z$,
the two actual mapped complexes satisfy
$$H^n(F\operatorname{Band}_{[p,p+1)}(M))\cong H^n(F(L_p[-p])).$$
Both maps come from the original deformation retract through the native additive
homotopy transport. Exactness of $F$ is not required.

Source: derived here. -/
def productTotalNativeBandHomologyImageMappedIso (F : D ⥤ E) [F.Additive] (n : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj
      (productTotalNativeBand M hneg p (p + 1))).homology n ≅
        ((F.mapHomologicalComplex (.up ℤ)).obj
          ((s.homologyImageModel)⟦-(p : ℤ)⟧)).homology n :=
  (F.mapHomotopyEquiv (productTotalNativeBandHomologyImageEquiv M hneg p s)).toHomologyIso n

variable (F G : D ⥤ E) [F.Additive] [G.Additive] (τ : F ⟶ G)

/-- **Arbitrary coefficient maps commute with the forward band homology reader.**
For the same $D,E,M,p,s$, additive $F,G:D\to E$, $\tau:F\to G$ and
$n\in\mathbb Z$, write $\rho_F$ for the earned mapped homology isomorphism.
The actual degree-$n$ coefficient maps satisfy
$$\rho_F\,H^n(\tau_{L_p[-p]})=H^n(\tau_{\operatorname{Band}})\,\rho_G.$$
The transformation $\tau$ is arbitrary and the row splitting $s$ is kept fixed.

Source: derived here. -/
theorem productTotalNativeBandHomologyImageMappedIso_hom_naturality (n : ℤ) :
    (productTotalNativeBandHomologyImageMappedIso M hneg p s F n).hom ≫
        homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app
          ((s.homologyImageModel)⟦-(p : ℤ)⟧)) n =
      homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app
        (productTotalNativeBand M hneg p (p + 1))) n ≫
          (productTotalNativeBandHomologyImageMappedIso M hneg p s G n).hom := by
  change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map
      (productTotalNativeBandHomologyImageEquiv M hneg p s).hom) n ≫
      homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app
        ((s.homologyImageModel)⟦-(p : ℤ)⟧)) n =
    homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app
      (productTotalNativeBand M hneg p (p + 1))) n ≫
      homologyMap ((G.mapHomologicalComplex (.up ℤ)).map
      (productTotalNativeBandHomologyImageEquiv M hneg p s).hom) n
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun f => homologyMap f n)
    ((τ.mapHomologicalComplex (.up ℤ)).naturality
      (productTotalNativeBandHomologyImageEquiv M hneg p s).hom)

/-- **Arbitrary coefficient maps commute with the inverse band homology reader.**
For the same $D,E,M,p,s,F,G,\tau,n$, the inverse maps of the earned retract obey
$$\rho_F^{-1}H^n(\tau_{\operatorname{Band}})
  =H^n(\tau_{L_p[-p]})\rho_G^{-1}.$$
Both routes use the original image inclusion and the original signed band inverse.

Source: derived here. -/
theorem productTotalNativeBandHomologyImageMappedIso_inv_naturality (n : ℤ) :
    (productTotalNativeBandHomologyImageMappedIso M hneg p s F n).inv ≫
        homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app
          (productTotalNativeBand M hneg p (p + 1))) n =
      homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app
        ((s.homologyImageModel)⟦-(p : ℤ)⟧)) n ≫
          (productTotalNativeBandHomologyImageMappedIso M hneg p s G n).inv := by
  change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map
      (productTotalNativeBandHomologyImageEquiv M hneg p s).inv) n ≫
      homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app
        (productTotalNativeBand M hneg p (p + 1))) n =
    homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app
      ((s.homologyImageModel)⟦-(p : ℤ)⟧)) n ≫
      homologyMap ((G.mapHomologicalComplex (.up ℤ)).map
      (productTotalNativeBandHomologyImageEquiv M hneg p s).inv) n
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun f => homologyMap f n)
    ((τ.mapHomologicalComplex (.up ℤ)).naturality
      (productTotalNativeBandHomologyImageEquiv M hneg p s).inv)

end Coefficients

end HomologicalComplex₂
