/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalPrefixKernelRow
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSplitRowKInjective

/-!
# K-injectivity of finite Cartan-Eilenberg prefixes

Let \(C\) be abelian and \(Q\) an integer Cartan-Eilenberg resolution of \(A^{\mathrm{op}}\). Assume its bicomplex
total exists, and let \(P_p\) be the quotient recording its first \(p\) nonnegative resolution coordinates. The
projections are required to satisfy their coordinate identities.

The kernel of \(P_{p+1}\to P_p\) is the split cochain row in resolution degree \(p\), shifted by \(-p\). These rows
are K-injective, the transition has degreewise sections, and the kernel sequence is short exact. Starting with
\(P_0=0\), finite-extension induction proves that every \(P_p\) is K-injective, for arbitrary unbounded \(A\).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ Opposite

universe u v

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : CochainComplex C ℤ} (Q : CartanEilenbergResolutionInt A.op)
  [Q.bicomplex.HasTotal (.down ℤ)]
  (π : ∀ p n, Q.bicomplex.oppositeTotalComplex.X n ⟶
    ProductTotalPrefix.terms Q.bicomplex p n)
  (hπ : ∀ p n (r : Fin p), π p n ≫
    Pi.π (fun s : Fin p => ProductTotalPrefix.cell Q.bicomplex n (s : ℕ)) r =
      Q.bicomplex.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega))

/--
Every quotient \(P_p\) of the product total of \(Q\), with projections satisfying the diagonal-coordinate
identities, is K-injective.
-/
theorem productPrefix_isKInjective (p : ℕ) :
    (ProductTotalPrefix.quotientComplex Q.bicomplex π hπ Q.vanishes p).IsKInjective := by
  induction p with
  | zero =>
      have hz (n : ℤ) : IsZero (ProductTotalPrefix.terms Q.bicomplex 0 n) := by
        apply (IsZero.iff_id_eq_zero _).2
        apply Pi.hom_ext
        intro r
        exact Fin.elim0 r
      have hx (n : ℤ) : IsZero
          ((ProductTotalPrefix.quotientComplex Q.bicomplex π hπ Q.vanishes 0).X n) :=
        (hz n).of_iso (ProductTotalPrefix.degreeIso Q.bicomplex π hπ Q.vanishes 0 n)
      letI (n : ℤ) : Injective
          ((ProductTotalPrefix.quotientComplex Q.bicomplex π hπ Q.vanishes 0).X n) :=
        (hx n).injective
      exact CochainComplex.isKInjective_of_zero_differentials _
        (fun i j => (hx i).eq_zero_of_src _)
  | succ p ih =>
      let χ := ProductTotalPrefix.transition Q.bicomplex π hπ Q.vanishes (Nat.le_succ p)
      let S := ShortComplex.kernelSequence χ
      letI : Epi χ := ProductTotalPrefix.transition_epi
        Q.bicomplex π hπ Q.vanishes (Nat.le_succ p)
      have hS : S.ShortExact where
        exact := ShortComplex.kernelSequence_exact χ
        mono_f := inferInstance
        epi_g := inferInstance
      letI : (Q.rowCochain (p : ℤ)).IsKInjective := Q.rowCochain_isKInjective (p : ℤ)
      letI : ((Q.rowCochain (p : ℤ))⟦-(p : ℤ)⟧).IsKInjective := inferInstance
      let e : kernel χ ≅ (Q.rowCochain (p : ℤ))⟦-(p : ℤ)⟧ :=
        ProductTotalPrefix.kernelRowIso Q.bicomplex π hπ Q.vanishes p
      letI : (kernel χ).IsKInjective := CochainComplex.isKInjective_of_iso e.symm
      letI : (ProductTotalPrefix.quotientComplex Q.bicomplex π hπ Q.vanishes p).IsKInjective := ih
      exact CochainComplex.isKInjective_of_shortExact_degreewise_sections S hS
        (fun n => ProductTotalPrefix.transitionSection Q.bicomplex π hπ Q.vanishes p (p + 1) n)
        (fun n => ProductTotalPrefix.transitionSection_transition
          Q.bicomplex π hπ Q.vanishes (Nat.le_succ p) n)

end CategoryTheory.CartanEilenbergResolutionInt
