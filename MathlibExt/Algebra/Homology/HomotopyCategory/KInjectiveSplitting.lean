/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexAcyclicLimit
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomologySequence
public meta import Lean.Elab.Tactic.Omega

/-!
# K-injective split complexes and finite extensions

Let \(C\) be abelian. An integer cochain complex with zero differentials and injective terms is K-injective in
every degree range. A splitting identifies a cochain complex with its zero-differential homology complex; injective
homology therefore implies K-injectivity.

For a short exact sequence \(0\to X_1\to X_2\to X_3\to0\) of cochain complexes, degreewise sections of \(X_2\to
X_3\) make its fixed-source Hom sequence short exact. If \(X_1\) and \(X_3\) are K-injective, then so is \(X_2\).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/--
An integer cochain complex \(K\) whose differentials are zero and whose terms \(K_n\) are injective is K-injective,
with arbitrary support.
-/
theorem isKInjective_of_zero_differentials (K : CochainComplex C ℤ)
    (hd : ∀ i j : ℤ, K.d i j = 0) [∀ i : ℤ, Injective (K.X i)] : K.IsKInjective where
  nonempty_homotopy_zero {A} f hA := by
    let e (i : ℤ) : (A.sc' (i - 1) i (i + 1)).Exact :=
      (HomologicalComplex.exactAt_iff' A (i - 1) i (i + 1)
        ((ComplexShape.up ℤ).prev_eq' (by change (i - 1) + 1 = i; omega))
        ((ComplexShape.up ℤ).next_eq' (by rfl))).1 (hA i)
    have hf (i : ℤ) : A.d (i - 1) i ≫ f.f i = 0 := by
      rw [← f.comm, hd, comp_zero]
    let b (i : ℤ) : A.X (i + 1) ⟶ K.X i := (e i).descToInjective (f.f i) (hf i)
    have hb (i : ℤ) : A.d i (i + 1) ≫ b i = f.f i :=
      (e i).comp_descToInjective (f.f i) (hf i)
    let z : HomComplex.Cochain A K (-1) :=
      HomComplex.Cochain.mk (fun p q hpq =>
        (A.XIsoOfEq (show p = q + 1 by omega)).hom ≫ b q)
    have hz : HomComplex.δ (-1) 0 z = HomComplex.Cochain.ofHom f := by
      apply HomComplex.Cochain.ext
      intro p q hpq
      have hq : q = p := by omega
      subst q
      rw [HomComplex.δ_v (-1) 0 (by omega) z p p (by omega)
        (p - 1) (p + 1) (by omega) (by omega)]
      simpa only [hd, comp_zero, zero_add, Int.negOnePow_zero, one_smul,
        z, HomComplex.Cochain.mk_v, HomologicalComplex.XIsoOfEq_rfl,
        Iso.refl_hom, Category.id_comp, HomComplex.Cochain.ofHom_v] using hb p
    exact ⟨(HomComplex.Cochain.equivHomotopy f 0).symm
      ⟨z, by simpa only [HomComplex.Cochain.ofHom_zero, add_zero] using hz.symm⟩⟩

/--
A cochain complex with a splitting and injective homology objects is K-injective.
-/
theorem isKInjective_of_splitting (K : CochainComplex C ℤ)
    (s : HomologicalComplex.Splitting K)
    [∀ i : ℤ, Injective (K.homology i)] : K.IsKInjective := by
  letI (i : ℤ) : Injective ((HomologicalComplex.homologyZeroComplex K).X i) :=
    inferInstanceAs (Injective (K.homology i))
  letI : (HomologicalComplex.homologyZeroComplex K).IsKInjective :=
    isKInjective_of_zero_differentials _ (HomologicalComplex.homologyZeroComplex_d K)
  exact s.homotopyEquivHomology.symm.isKInjective

/--
For any fixed cochain complex \(A\), a short exact sequence \(S\) with degreewise sections of its final map induces
a short exact sequence of Hom complexes \(\mathrm{HomComplex}(A,S)\).
-/
theorem HomComplex.map_shortExact_of_degreewise_sections
    (A : CochainComplex C ℤ) (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact)
    (s : ∀ i : ℤ, S.X₃.X i ⟶ S.X₂.X i)
    (hs : ∀ i : ℤ, s i ≫ S.g.f i = 𝟙 _) :
    (S.map (HomComplex.functorRight A)).ShortExact := by
  let F := HomComplex.functorRight A
  letI : Mono S.f := hS.mono_f
  letI : PreservesLimit (parallelPair S.g 0) F := inferInstance
  have hker : IsLimit (KernelFork.ofι (F.map S.f) (S.map F).zero) :=
    KernelFork.mapIsLimit _ hS.exact.fIsKernel F
  have hepi : Epi (F.map S.g) :=
    HomologicalComplex.epi_of_epi_f _ (fun n =>
      (show SplitEpi ((F.map S.g).f n) from
        { section_ := HomComplex.gradedSection A s n
          id := HomComplex.gradedSection_comp_mapRight A S.g s hs n }).epi)
  exact
    { exact := (S.map F).exact_of_f_is_kernel hker
      mono_f := mono_of_isLimit_fork hker
      epi_g := hepi }

/--
In a short exact sequence of cochain complexes with degreewise sections of its final map, K-injectivity of both
outer complexes implies K-injectivity of the middle complex.
-/
theorem isKInjective_of_shortExact_degreewise_sections
    (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    (s : ∀ i : ℤ, S.X₃.X i ⟶ S.X₂.X i)
    (hs : ∀ i : ℤ, s i ≫ S.g.f i = 𝟙 _)
    [S.X₁.IsKInjective] [S.X₃.IsKInjective] : S.X₂.IsKInjective := by
  apply isKInjective_of_homComplex_acyclic
  intro A hA
  have hmap := HomComplex.map_shortExact_of_degreewise_sections A S hS s hs
  have h₁ := HomComplex.acyclic_of_isKInjective A S.X₁ hA
  have h₃ := HomComplex.acyclic_of_isKInjective A S.X₃ hA
  intro n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ n).2
  have he := hmap.homology_exact₂ n
  exact he.isZero_X₂
    ((h₁ n).isZero_homology.eq_zero_of_src _)
    ((h₃ n).isZero_homology.eq_zero_of_tgt _)

end CochainComplex
