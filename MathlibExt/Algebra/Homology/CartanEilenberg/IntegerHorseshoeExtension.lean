/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntegerHorseshoeRowAugmentation

/-!
# Extension of the actual integer-original horseshoe bicomplex

Only the natural resolution index is extended to all integers, using
the native positive inclusion. The original complex index and its
actual augmentation stay fixed. Native evaluation/extension charts
identify every nonnegative resolution row; negative rows are zero.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
universe u v

namespace HomologicalComplex.IntegerCartanEilenberg.Data

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A : ChainComplex C ℤ} (P : Data A)

/-- **Resolution Embedding.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The positive embedding $\mathbb
N\hookrightarrow\mathbb Z$, $r\mapsto r$, preserves the downwards differential shape.

Source: derived here. -/
abbrev resolutionEmbedding := ComplexShape.embeddingUpNat.op

/-- **Integer resolution bicomplex.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. Extend the resolution direction by zero in negative
degrees and retain the integer complex direction. The resulting bicomplex has $Q_{p,r}=0$ for
$r<0$.

Source: derived here. -/
def integerBicomplex : HomologicalComplex₂ C (.down ℤ) (.down ℤ) :=
  (((resolutionEmbedding.extendFunctor C).mapHomologicalComplex (.down ℤ)).obj P.termComplex)

/-- **Row Iso.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain complex.
Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to H_p(A))$
for its boundary object. For chosen projective resolutions of $B_p(A)$ and $H_p(A)$, the two
horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Let $Q_{p,r}$ be
the integer extension in resolution degree $r$, and let $u_p:Q_{p,0}\to A_p$ be its
augmentation. In each $r\in\mathbb N$, extension followed by evaluation identifies the
resolution row of $Q$ with the corresponding unextended horseshoe row.

Source: derived here. -/
def integerRowIso (r : ℕ) :
    P.integerBicomplex.flip.X (r : ℤ) ≅ P.bicomplex.X r :=
  (Functor.mapHomologicalComplexCompIso
    (resolutionEmbedding.extendFunctorCompEvalIso C (i := r) (i' := (r : ℤ)) rfl)
    (.down ℤ)).app P.termComplex

@[simp]
theorem integerRowIso_hom_f (r : ℕ) (p : ℤ) :
    (P.integerRowIso r).hom.f p =
      ((P.termResolution p).complex.extendXIso resolutionEmbedding
        (i := r) (i' := (r : ℤ)) rfl).hom :=
  rfl

/-- **Restricted Rows.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed chain
complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and $B_p(A)=\ker(Z_p(A)\to
H_p(A))$ for its boundary object. For chosen projective resolutions of $B_p(A)$ and $H_p(A)$,
the two horseshoes give a cycle resolution $S_p$ and a term resolution $R_p\to A_p$. Let
$Q_{p,r}$ be the integer extension in resolution degree $r$, and let $u_p:Q_{p,0}\to A_p$ be
its augmentation. Restrict the extended bicomplex to nonnegative resolution degrees while
keeping its integer complex degree.

Source: derived here. -/
def restrictedIntegerRows : HomologicalComplex₂ C (.down ℕ) (.down ℤ) :=
  (resolutionEmbedding.restrictionFunctor (ChainComplex C ℤ)).obj P.integerBicomplex.flip

/-- **Restricted Rows Iso.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. Restriction identifies the extended bicomplex with
the unextended horseshoe bicomplex, including both differentials.

Source: derived here. -/
def restrictedIntegerRowsIso : P.restrictedIntegerRows ≅ P.bicomplex :=
  HomologicalComplex.Hom.isoOfComponents (fun r => P.integerRowIso r)
    (fun r s _ => by
      ext p
      change
        ((P.termResolution p).complex.extendXIso resolutionEmbedding
          (i := r) (i' := (r : ℤ)) rfl).hom ≫
            (P.termResolution p).complex.d r s =
          ((P.termResolution p).complex.extend resolutionEmbedding).d (r : ℤ) (s : ℤ) ≫
            ((P.termResolution p).complex.extendXIso resolutionEmbedding
              (i := s) (i' := (s : ℤ)) rfl).hom
      rw [HomologicalComplex.extend_d_eq _ _ rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- **Integer-row augmentation.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The map $u:Q_{\bullet,0}\to A$ is the degree-zero
horseshoe augmentation transported through the extension coordinates.

Source: derived here. -/
def integerAugmentation : P.integerBicomplex.flip.X 0 ⟶ A :=
  (P.integerRowIso 0).hom ≫ P.rowZeroAugmentation

@[simp]
theorem integerAugmentation_f (p : ℤ) :
    P.integerAugmentation.f p =
      ((P.termResolution p).complex.extendXIso resolutionEmbedding
        (i := 0) (i' := 0) rfl).hom ≫ (P.termResolution p).π.f 0 :=
  rfl

/-- **Augmentation vertical zero.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The incoming resolution differential is killed by
the augmentation: $u_p\circ d_{1,0}=0$.

Source: derived here. -/
theorem integerAugmentation_vertical_zero (p : ℤ) :
    (P.integerBicomplex.X p).d 1 0 ≫ P.integerAugmentation.f p = 0 := by
  rw [P.integerAugmentation_f]
  change ((P.termResolution p).complex.extend resolutionEmbedding).d 1 0 ≫ _ = 0
  rw [HomologicalComplex.extend_d_eq _ _ (i := 1) (j := 0) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h := (P.termResolution p).π.comm 1 0
  have h' : (P.termResolution p).complex.d 1 0 ≫ (P.termResolution p).π.f 0 = 0 := by
    simpa using h.symm
  rw [h', comp_zero]

/-- **Bicomplex negative.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. The extended term $Q_{p,r}$ vanishes for $r<0$, with
no bound on $p$ or on $A$.

Source: derived here. -/
theorem integerBicomplex_negative (p r : ℤ) (hr : r < 0) :
    IsZero ((P.integerBicomplex.X p).X r) := by
  change IsZero (((P.termResolution p).complex.extend resolutionEmbedding).X r)
  exact HomologicalComplex.isZero_extend_X _ _ _ (by
    intro n hn
    change (n : ℤ) = r at hn
    have hnonneg : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    omega)

/-- **Bicomplex projective.** Let $\mathcal C$ be an abelian category and $A$ an integer-indexed
chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. Every $Q_{p,r}$ is projective, including the zero
terms in negative resolution degrees.

Source: derived here. -/
theorem integerBicomplex_projective (p r : ℤ) :
    Projective ((P.integerBicomplex.X p).X r) := by
  letI : ∀ n : ℕ, Projective ((P.termResolution p).complex.X n) :=
    (P.termResolution p).projective
  change Projective (((P.termResolution p).complex.extend resolutionEmbedding).X r)
  infer_instance

/-- **Of Normalized Bicomplex zero.** Let $\mathcal C$ be an abelian category and $A$ an
integer-indexed chain complex. Write $Z_p(A)$ and $H_p(A)$ for its cycles and homology, and
$B_p(A)=\ker(Z_p(A)\to H_p(A))$ for its boundary object. For chosen projective resolutions of
$B_p(A)$ and $H_p(A)$, the two horseshoes give a cycle resolution $S_p$ and a term resolution
$R_p\to A_p$. Let $Q_{p,r}$ be the integer extension in resolution degree $r$, and let
$u_p:Q_{p,0}\to A_p$ be its augmentation. For the zero-normalized construction, $A_p=0$
implies $Q_{p,r}=0$ for every integer $r$.

Source: derived here. -/
theorem ofNormalized_integerBicomplex_zero [HasProjectiveResolutions C]
    (A : ChainComplex C ℤ) (p r : ℤ) (hX : IsZero (A.X p)) :
    IsZero ((((ofNormalized A).integerBicomplex.X p).X r)) := by
  let P := ofNormalized A
  change IsZero (((P.termResolution p).complex.extend resolutionEmbedding).X r)
  by_cases hr : ∃ n : ℕ, resolutionEmbedding.f n = r
  · obtain ⟨n, hn⟩ := hr
    exact (ofNormalized_termResolution_X_isZero A p n hX).of_iso
      ((P.termResolution p).complex.extendXIso resolutionEmbedding hn)
  · exact HomologicalComplex.isZero_extend_X _ _ _ (by
      intro n hn
      exact hr ⟨n, hn⟩)

end HomologicalComplex.IntegerCartanEilenberg.Data
