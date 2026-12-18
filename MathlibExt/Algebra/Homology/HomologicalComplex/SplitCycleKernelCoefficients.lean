/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplitPairCoefficientPreservation
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitDegree

/-!
# Coefficients on the actual kernel of the homology projection

For a shape-\(c\) complex \(K\) with native splitting \(s\), use its
original cycle projection \(\pi_i:Z_i(K)\to H_i(K)\). The existing
boundary-kernel projection and homology section make the native kernel
sequence of \(\pi_i\) a split pair.

An additive coefficient functor therefore preserves this individual kernel.
The native comparison \(F(\ker\pi_i)\cong\ker(F\pi_i)\) retains the
original inclusion and projection. It is natural in arbitrary coefficient
transformations and original complex maps, with no global exactness premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {K L : HomologicalComplex C c}

/-- **The actual cycle homology kernel sequence has its native splitting.**
For abelian \(C\), an arbitrary-shape complex \(K\), splitting \(s\),
and degree \(i\), the original \(r_i:Z_i\to\ker\pi_i\) and
\(t_i:H_i\to Z_i\) split the native sequence
\(\ker\pi_i\to Z_i\xrightarrow{\pi_i}H_i\).

Source: derived here. -/
def homologyKernelSequenceSplitting (s : Splitting K) (i : I) :
    (ShortComplex.kernelSequence (K.homologyπ i)).Splitting where
  r := s.boundaryKernelProjection i
  s := s.homologyCycleSection i
  f_r := s.kernel_ι_boundaryKernelProjection i
  s_g := s.homologyCycleSection_homologyπ i
  id := by
    change s.boundaryKernelProjection i ≫ kernel.ι (K.homologyπ i) +
      K.homologyπ i ≫ s.homologyCycleSection i = 𝟙 _
    rw [s.boundaryKernelProjection_ι i, sub_add_cancel]

/-- **Additive coefficients preserve the actual homology-projection kernel.**
For abelian \(C,D\), original \(K,s,i\), and additive \(F:C\to D\),
the individual diagram \((\pi_i,0)\) is preserved. The original split pair,
not an assumed exact coefficient functor, earns this certificate.

Source: derived here. -/
theorem preservesKernel_homologyπ (s : Splitting K) (F : C ⥤ D)
    [F.Additive] (i : I) : PreservesLimit (parallelPair (K.homologyπ i) 0) F :=
  (s.homologyKernelSequenceSplitting i).preservesKernel_of_splitPair F

/-- **The original boundary kernel has its native coefficient isomorphism.**
For abelian \(C,D\), shape \(c\), actual \(K,s,i\), and additive \(F\),
the existing native preservation isomorphism gives
\(F(\ker\pi_i)\cong\ker(F\pi_i)\). Its hypothesis is earned above.

Source: derived here. -/
def homologyKernelCoefficientIso (s : Splitting K) (F : C ⥤ D) [F.Additive] (i : I) :
    F.obj (kernel (K.homologyπ i)) ≅ kernel (F.map (K.homologyπ i)) := by
  letI := s.preservesKernel_homologyπ F i
  exact PreservesKernel.iso F _

/-- **The coefficient isomorphism has the actual native forward map.** For
abelian \(C,D\), original \(K,s,i\), and additive \(F\), its forward map
is \(\mathrm{kernelComparison}(\pi_i,F)\), with no alternative kernel chosen.

Source: derived here. -/
theorem homologyKernelCoefficientIso_hom (s : Splitting K) (F : C ⥤ D)
    [F.Additive] (i : I) :
    (s.homologyKernelCoefficientIso F i).hom = kernelComparison (K.homologyπ i) F := by
  letI := s.preservesKernel_homologyπ F i
  exact PreservesKernel.iso_hom F _

/-- **The original kernel inclusion is preserved by the coefficient map.**
For the actual \(K,s,i,F\) in abelian \(C,D\), one has
\(\iota_{F\pi_i}u_{F,i}=F(\iota_{\pi_i})\).

Source: derived here. -/
@[reassoc]
theorem homologyKernelCoefficientIso_ι (s : Splitting K) (F : C ⥤ D)
    [F.Additive] (i : I) :
    (s.homologyKernelCoefficientIso F i).hom ≫ kernel.ι (F.map (K.homologyπ i)) =
      F.map (kernel.ι (K.homologyπ i)) := by
  rw [homologyKernelCoefficientIso_hom, kernelComparison_comp_ι]

/-- **The reverse coefficient map preserves the same inclusion.** Under the
abelian-category, original splitting and additive-coefficient hypotheses,
\(F(\iota_{\pi_i})u_{F,i}^{-1}=\iota_{F\pi_i}\).

Source: derived here. -/
@[reassoc]
theorem homologyKernelCoefficientIso_inv_ι (s : Splitting K) (F : C ⥤ D)
    [F.Additive] (i : I) :
    (s.homologyKernelCoefficientIso F i).inv ≫ F.map (kernel.ι (K.homologyπ i)) =
      kernel.ι (F.map (K.homologyπ i)) := by
  rw [← s.homologyKernelCoefficientIso_ι F i, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- **The original boundary retraction retains its coefficient projection.**
For \(K,s,i,F\) as above, \(F(r_i)\) followed by the kernel comparison
has inclusion \(1-F(t_i)F(\pi_i)\). These are the original maps on
\(F(Z_i)\), not the cycle objects of a proposed replacement complex.

Source: derived here. -/
@[reassoc]
theorem homologyKernelCoefficientIso_retraction (s : Splitting K) (F : C ⥤ D)
    [F.Additive] (i : I) :
    F.map (s.boundaryKernelProjection i) ≫ (s.homologyKernelCoefficientIso F i).hom ≫
        kernel.ι (F.map (K.homologyπ i)) =
      𝟙 (F.obj (K.cycles i)) - F.map (K.homologyπ i) ≫ F.map (s.homologyCycleSection i) := by
  rw [homologyKernelCoefficientIso_ι, ← F.map_comp, s.boundaryKernelProjection_ι i,
    F.map_sub, F.map_id, F.map_comp]

/-- **Arbitrary coefficient transformations preserve the original kernel chart.**
Let \(C,D\) be abelian, let \(K\) have arbitrary shape and splitting \(s\),
and let additive \(F,G:C\to D\) have any \(\tau:F\to G\). For each \(i\),
the original naturality square of \(\pi_i\) induces the native kernel map,
which commutes with \(u_{F,i},u_{G,i}\).

Source: derived here. -/
theorem homologyKernelCoefficientIso_coefficient_naturality (s : Splitting K)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    (s.homologyKernelCoefficientIso F i).hom ≫
        kernel.map (F.map (K.homologyπ i)) (G.map (K.homologyπ i))
          (τ.app (K.cycles i)) (τ.app (K.homology i)) (τ.naturality _) =
      τ.app (kernel (K.homologyπ i)) ≫ (s.homologyKernelCoefficientIso G i).hom := by
  apply (cancel_mono (kernel.ι (G.map (K.homologyπ i)))).mp
  rw [Category.assoc, kernel.lift_ι, ← Category.assoc, homologyKernelCoefficientIso_ι,
    Category.assoc, homologyKernelCoefficientIso_ι]
  exact τ.naturality _

/-- **The inverse original kernel charts have the same coefficient square.**
For the actual \(K,s,i\), additive \(F,G\), and arbitrary \(\tau\), the
native kernel map of \((F\pi_i,G\pi_i)\) also commutes with the inverse charts.

Source: derived here. -/
theorem homologyKernelCoefficientIso_coefficient_inv_naturality (s : Splitting K)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    kernel.map (F.map (K.homologyπ i)) (G.map (K.homologyπ i))
        (τ.app (K.cycles i)) (τ.app (K.homology i)) (τ.naturality _) ≫
          (s.homologyKernelCoefficientIso G i).inv =
      (s.homologyKernelCoefficientIso F i).inv ≫ τ.app (kernel (K.homologyπ i)) := by
  apply (cancel_epi (s.homologyKernelCoefficientIso F i).hom).mp
  rw [← Category.assoc, homologyKernelCoefficientIso_coefficient_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- **Original complex maps preserve the actual kernel coefficient charts.**
Let \(K,L\) have shape \(c\) in abelian \(C\), actual splittings \(s,t\),
and any complex map \(\phi:K\to L\). For additive \(F:C\to D\), the
native kernel map of the original cycle/homology square commutes with
\(u_{F,s,i},u_{F,t,i}\). No compatibility with chosen reverse maps is assumed.

Source: derived here. -/
theorem homologyKernelCoefficientIso_source_naturality
    (s : Splitting K) (t : Splitting L) (φ : K ⟶ L) (F : C ⥤ D) [F.Additive] (i : I) :
    (s.homologyKernelCoefficientIso F i).hom ≫
        kernel.map (F.map (K.homologyπ i)) (F.map (L.homologyπ i))
          (F.map (cyclesMap φ i)) (F.map (homologyMap φ i))
          (by rw [← F.map_comp, homologyπ_naturality, F.map_comp]) =
      F.map (kernel.map (K.homologyπ i) (L.homologyπ i)
        (cyclesMap φ i) (homologyMap φ i) (homologyπ_naturality φ i)) ≫
          (t.homologyKernelCoefficientIso F i).hom := by
  rw [homologyKernelCoefficientIso_hom, homologyKernelCoefficientIso_hom]
  exact kernelComparison_comp_kernel_map _ F _ _ _ (homologyπ_naturality φ i)

/-- **The original kernel chart is independent of the splitting certificate.**
For an arbitrary-shape \(K\) in abelian \(C\), two actual splittings \(s,t\),
additive \(F:C\to D\), and degree \(i\), their native kernel coefficient
isomorphisms are equal. The splitting only earns preservation of the same diagram.

Source: derived here. -/
theorem homologyKernelCoefficientIso_eq (s t : Splitting K) (F : C ⥤ D)
    [F.Additive] (i : I) : s.homologyKernelCoefficientIso F i =
      t.homologyKernelCoefficientIso F i := by
  apply Iso.ext
  rw [homologyKernelCoefficientIso_hom, homologyKernelCoefficientIso_hom]

end HomologicalComplex.Splitting
