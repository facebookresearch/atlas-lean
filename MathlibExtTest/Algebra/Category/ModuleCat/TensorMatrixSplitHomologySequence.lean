/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologySequenceInterchange
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologySequenceRetractions
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologySequenceConnecting
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyZeroSequences
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ZMod.Basic

/-!
# Two noninvertible tensor coefficients on an actual split homology sequence

Let \(C=\operatorname{Mod}_{\mathbb Z}\), \(U=\mathbb Z\), \(V=U^2\),
and \(T=(\mathbb Z/4)^2\). The original zero-differential integer complexes
on \(U,V,U\), with first-coordinate inclusion and second-coordinate
projection, form a native split short complex.

For the native \(F(X)=X\otimes_{\mathbb Z}T\), use coefficient operators
\(P(y,z)=(y,0)\) and \(Q(y,z)=(z,0)\). Their native natural transformations
\(\alpha,\beta:F\to F\) are nonzero and noninvertible. They satisfy
\(\beta\alpha=0\), \(\alpha\beta=\beta\), and \(\beta^2=0\) in ordinary
mathematical composition order. The original homology-sequence maps retain
these compositions, and \(\beta\)'s induced sequence map is nonzero.
Both coefficient sequences are short exact because the original complex
sequence is split; no global exactness of the tensor functor is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex

namespace MathlibExtTest.TensorMatrixSplitHomologySequence

private abbrev C := ModuleCat.{0} ℤ
private abbrev U : C := ModuleCat.of ℤ ℤ
private abbrev V : C := ModuleCat.of ℤ (ℤ × ℤ)

/-- **The original rank-two torsion coefficient.** Let
\(T=(\mathbb Z/4)^2\) with the native integer module action and smallest-universe carrier.

Source: derived here. -/
abbrev T : C := ModuleCat.of ℤ (ZMod 4 × ZMod 4)

/-- **The first original coefficient operator.** The actual integer-linear
map \(P:T\to T\) sends \((y,z)\) to \((y,0)\).

Source: derived here. -/
def P : T ⟶ T := ModuleCat.ofHom
  { toFun := fun x => (x.1, 0)
    map_add' := by intro x y; apply Prod.ext <;> simp
    map_smul' := by intro r x; apply Prod.ext <;> simp }

/-- **The second original coefficient operator.** The actual integer-linear
map \(Q:T\to T\) sends \((y,z)\) to \((z,0)\).

Source: derived here. -/
def Q : T ⟶ T := ModuleCat.ofHom
  { toFun := fun x => (x.2, 0)
    map_add' := by intro x y; apply Prod.ext <;> simp
    map_smul' := by intro r x; apply Prod.ext <;> simp }

private theorem P_Q_zero : P ≫ Q = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> rfl

private theorem Q_P_eq : Q ≫ P = Q := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> rfl

private theorem Q_square_zero : Q ≫ Q = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> rfl

private theorem P_ne_zero : P ≠ 0 := by
  intro h
  have hx := congrArg (fun f : T ⟶ T => (f.hom ((1 : ZMod 4), 0)).1) h
  change (1 : ZMod 4) = 0 at hx
  exact (by decide : (1 : ZMod 4) ≠ 0) hx

private theorem Q_ne_zero : Q ≠ 0 := by
  intro h
  have hx := congrArg (fun f : T ⟶ T => (f.hom (0, (1 : ZMod 4))).1) h
  change (1 : ZMod 4) = 0 at hx
  exact (by decide : (1 : ZMod 4) ≠ 0) hx

/-- **The native tensor functor of the original coefficient module.** Let
\(F(X)=X\otimes_{\mathbb Z}T\), using the existing native coefficient-to-tensor-functor map.

Source: derived here. -/
abbrev F : C ⥤ C := (tensoringRight C).obj T

/-- **The first native coefficient transformation.** The original \(P:T\to T\)
induces \(\alpha:F\to F\) through the native right-tensor coefficient functor.

Source: derived here. -/
def alpha : F ⟶ F := (tensoringRight C).map P

/-- **The second native coefficient transformation.** The original \(Q:T\to T\)
induces \(\beta:F\to F\) through the same native right-tensor coefficient functor.

Source: derived here. -/
def beta : F ⟶ F := (tensoringRight C).map Q

private def unitIso : F.obj U ≅ T := λ_ T

private theorem alpha_unit_square : alpha.app U ≫ unitIso.hom = unitIso.hom ≫ P := by
  change U ◁ P ≫ (λ_ T).hom = (λ_ T).hom ≫ P
  exact leftUnitor_naturality P

private theorem beta_unit_square : beta.app U ≫ unitIso.hom = unitIso.hom ≫ Q := by
  change U ◁ Q ≫ (λ_ T).hom = (λ_ T).hom ≫ Q
  exact leftUnitor_naturality Q

private theorem alpha_unit_ne_zero : alpha.app U ≠ 0 := by
  intro h
  apply P_ne_zero
  apply (cancel_epi unitIso.hom).mp
  rw [← alpha_unit_square, h, zero_comp, comp_zero]

private theorem beta_unit_ne_zero : beta.app U ≠ 0 := by
  intro h
  apply Q_ne_zero
  apply (cancel_epi unitIso.hom).mp
  rw [← beta_unit_square, h, zero_comp, comp_zero]

/-- **The original coefficient compositions have distinct values.** The
native transformations induced by \(P,Q\) satisfy
\(\alpha\gg\beta=0\), \(\beta\gg\alpha=\beta\), and \(\beta\gg\beta=0\).
Both transformations are nonzero, as witnessed on the original integer unit.

Source: derived here. -/
theorem coefficient_compositions : alpha ≫ beta = 0 ∧ beta ≫ alpha = beta ∧
    beta ≫ beta = 0 ∧ alpha ≠ 0 ∧ beta ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [alpha, beta, ← Functor.map_comp, P_Q_zero, Functor.map_zero]
  · rw [alpha, beta, ← Functor.map_comp, Q_P_eq]
  · rw [beta, ← Functor.map_comp, Q_square_zero, Functor.map_zero]
  · intro h
    exact alpha_unit_ne_zero (congrArg (fun t : F ⟶ F => t.app U) h)
  · intro h
    exact beta_unit_ne_zero (congrArg (fun t : F ⟶ F => t.app U) h)

/-- **Both original coefficient transformations are noninvertible.** For
the actual \(F,\alpha,\beta\), the nonzero \(\beta\) killed by \(\alpha\)
and by itself obstructs invertibility of both transformations.

Source: derived here. -/
theorem coefficients_not_isIso : ¬ IsIso alpha ∧ ¬ IsIso beta := by
  constructor
  · intro h
    letI := h
    apply coefficient_compositions.2.2.2.2
    apply (cancel_epi alpha).mp
    rw [coefficient_compositions.1, comp_zero]
  · intro h
    letI := h
    apply coefficient_compositions.2.2.2.2
    apply (cancel_epi beta).mp
    rw [coefficient_compositions.2.2.1, comp_zero]

private def A : ChainComplex C ℤ where
  X := fun _ => U
  d := fun _ _ => 0
  shape := by intro i j h; rfl
  d_comp_d' := by intro i j k hij hjk; simp

private def B : ChainComplex C ℤ where
  X := fun _ => V
  d := fun _ _ => 0
  shape := by intro i j h; rfl
  d_comp_d' := by intro i j k hij hjk; simp

private def inl : U ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (x, 0)
    map_add' := by intro x y; apply Prod.ext <;> simp
    map_smul' := by intro r x; apply Prod.ext <;> simp }

private def fst : V ⟶ U := ModuleCat.ofHom
  { toFun := Prod.fst
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

private def inr : U ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (0, x)
    map_add' := by intro x y; apply Prod.ext <;> simp
    map_smul' := by intro r x; apply Prod.ext <;> simp }

private def snd : V ⟶ U := ModuleCat.ofHom
  { toFun := Prod.snd
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

private def inclusion : A ⟶ B where
  f := fun _ => inl
  comm' := by intro i j hij; simp [A, B]

private def retraction : B ⟶ A where
  f := fun _ => fst
  comm' := by intro i j hij; simp [A, B]

private def sectionMap : A ⟶ B where
  f := fun _ => inr
  comm' := by intro i j hij; simp [A, B]

private def projection : B ⟶ A where
  f := fun _ => snd
  comm' := by intro i j hij; simp [A, B]

private theorem inclusion_projection : inclusion ≫ projection = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The original split short complex of zero-differential integer complexes.**
The actual \(S=(A\to B\to A)\) has constant terms \(U,V,U\), all
differentials zero, first-coordinate inclusion and second-coordinate projection.

Source: derived here. -/
def S : ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk inclusion projection inclusion_projection

private def sourceSplitting : S.Splitting where
  r := retraction
  s := sectionMap
  f_r := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  s_g := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  id := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1 + 0, 0 + x.2) = x
    apply Prod.ext <;> simp only [add_zero, zero_add]

private def sA : HomologicalComplex.Splitting A := Splitting.ofZero (by intro i j; rfl)
private def sB : HomologicalComplex.Splitting B := Splitting.ofZero (by intro i j; rfl)

private def stalkIso : A.homology 0 ≅ U :=
  zeroDifferentialHomologyIso A 0 (by intro i j; rfl)

/-- **The two actual coefficient homology sequences are short exact.**
For the original native \(S\), its actual splitting, tensor coefficient \(F\),
and degree zero, both \(F(H_0S)\) and \(H_0(FS)\) are split short exact.
No global exactness of the tensor functor is assumed.

Source: derived here. -/
theorem actual_coefficient_sequences_shortExact :
    ((ordinaryHomologySequence S 0).map F).ShortExact ∧
      (ordinaryHomologySequence (S.map (F.mapHomologicalComplex (ComplexShape.down ℤ)))
        0).ShortExact :=
  ordinaryHomologySequence_coefficients_shortExact sourceSplitting F 0

private theorem mapped_sequence_beta_ne_zero :
    ordinaryHomologySequenceCoefficientMap S F F beta 0 ≠ 0 := by
  intro h
  let e := ordinaryHomologySequenceCoefficientIso S sA sB sA F 0
  have hh : (ordinaryHomologySequence S 0).mapNatTrans beta = 0 := by
    apply (cancel_epi e.hom).mp
    change e.hom ≫ (ordinaryHomologySequence S 0).mapNatTrans beta = e.hom ≫ 0
    rw [← ordinaryHomologySequenceCoefficientIso_naturality S sA sB sA F F beta 0,
      h, zero_comp, comp_zero]
  have ha := congrArg (fun f => f.τ₁) hh
  change beta.app (A.homology 0) = 0 at ha
  apply beta_unit_ne_zero
  apply (cancel_epi (F.map stalkIso.hom)).mp
  rw [beta.naturality stalkIso.hom, ha, zero_comp, comp_zero]

/-- **The noninvertible coefficients retain distinct composition values on homology.**
For the original \(S,F,\alpha,\beta\) in degree zero, let \(a,b\) be
their actual homology-sequence maps. Then \(a\gg b=0\), \(b\gg a=b\),
\(b\gg b=0\), and \(b\ne0\). These are full native short-complex maps.

Source: derived here. -/
theorem homology_sequence_compositions :
    ordinaryHomologySequenceCoefficientMap S F F alpha 0 ≫
        ordinaryHomologySequenceCoefficientMap S F F beta 0 = 0 ∧
    ordinaryHomologySequenceCoefficientMap S F F beta 0 ≫
        ordinaryHomologySequenceCoefficientMap S F F alpha 0 =
      ordinaryHomologySequenceCoefficientMap S F F beta 0 ∧
    ordinaryHomologySequenceCoefficientMap S F F beta 0 ≫
        ordinaryHomologySequenceCoefficientMap S F F beta 0 = 0 ∧
    ordinaryHomologySequenceCoefficientMap S F F beta 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_, mapped_sequence_beta_ne_zero⟩
  · rw [← ordinaryHomologySequenceCoefficientMap_comp, coefficient_compositions.1,
      ordinaryHomologySequenceCoefficientMap_zero]
  · rw [← ordinaryHomologySequenceCoefficientMap_comp, coefficient_compositions.2.1]
  · rw [← ordinaryHomologySequenceCoefficientMap_comp, coefficient_compositions.2.2.1,
      ordinaryHomologySequenceCoefficientMap_zero]

/-- **The two actual homology coefficient maps do not commute.** For the
original split sequence in degree zero, the native maps induced by the
noninvertible \(\alpha,\beta\) have distinct products, because the surviving
\(\beta\) map is nonzero on the original unit-homology term.

Source: derived here. -/
theorem homology_sequence_noncommuting :
    ordinaryHomologySequenceCoefficientMap S F F alpha 0 ≫
        ordinaryHomologySequenceCoefficientMap S F F beta 0 ≠
      ordinaryHomologySequenceCoefficientMap S F F beta 0 ≫
        ordinaryHomologySequenceCoefficientMap S F F alpha 0 := by
  rw [homology_sequence_compositions.1, homology_sequence_compositions.2.1]
  exact homology_sequence_compositions.2.2.2.symm

/-- **Both coefficient routes commute with the native sequence comparison.**
For actual \(S,s_A,s_B,F\) and noninvertible \(\alpha,\beta\), the two
homology-sequence coefficient maps commute with the original canonical
sequence comparison and their native maps on \(F(H_0S)\).

Source: derived here. -/
theorem canonical_sequence_comparison_squares :
    ordinaryHomologySequenceCoefficientMap S F F alpha 0 ≫
        (ordinaryHomologySequenceCoefficientIso S sA sB sA F 0).hom =
      (ordinaryHomologySequenceCoefficientIso S sA sB sA F 0).hom ≫
        (ordinaryHomologySequence S 0).mapNatTrans alpha ∧
    ordinaryHomologySequenceCoefficientMap S F F beta 0 ≫
        (ordinaryHomologySequenceCoefficientIso S sA sB sA F 0).hom =
      (ordinaryHomologySequenceCoefficientIso S sA sB sA F 0).hom ≫
        (ordinaryHomologySequence S 0).mapNatTrans beta :=
  ⟨ordinaryHomologySequenceCoefficientIso_naturality S sA sB sA F F alpha 0,
    ordinaryHomologySequenceCoefficientIso_naturality S sA sB sA F F beta 0⟩

/-- **The noninvertible coefficients preserve the actual derived retraction and section.**
For the original \(S,F,\alpha,\beta\) in degree zero, let \(h\) be the
native splitting of its original homology sequence. The derived coefficient
splitting retains its retraction square for \(\alpha\) and section square
for \(\beta\), on the actual nonzero homology-sequence maps.

Source: derived here. -/
theorem actual_retraction_section_coefficient_squares :
    (mappedOrdinaryHomologySequenceSplitting S sA sB sA 0
        (ordinaryHomologySequenceSplitting sourceSplitting 0) F).r ≫
      (ordinaryHomologySequenceCoefficientMap S F F alpha 0).τ₁ =
        (ordinaryHomologySequenceCoefficientMap S F F alpha 0).τ₂ ≫
          (mappedOrdinaryHomologySequenceSplitting S sA sB sA 0
            (ordinaryHomologySequenceSplitting sourceSplitting 0) F).r ∧
    (mappedOrdinaryHomologySequenceSplitting S sA sB sA 0
        (ordinaryHomologySequenceSplitting sourceSplitting 0) F).s ≫
      (ordinaryHomologySequenceCoefficientMap S F F beta 0).τ₂ =
        (ordinaryHomologySequenceCoefficientMap S F F beta 0).τ₃ ≫
          (mappedOrdinaryHomologySequenceSplitting S sA sB sA 0
            (ordinaryHomologySequenceSplitting sourceSplitting 0) F).s :=
  ⟨mappedOrdinaryHomologySequenceSplitting_r_naturality S sA sB sA 0
      (ordinaryHomologySequenceSplitting sourceSplitting 0) F F alpha,
    mappedOrdinaryHomologySequenceSplitting_s_naturality S sA sB sA 0
      (ordinaryHomologySequenceSplitting sourceSplitting 0) F F beta⟩

/-- **The original and mapped native connecting maps vanish in every integer degree.**
For the displayed actual source splitting and coefficient \(F\), both
\(\delta_{n+1,n}\) maps are zero for every \(n\in\mathbb Z\). Their
vanishing is earned from the original split sequence, not assumed as a comparison.

Source: derived here. -/
theorem actual_connecting_maps_zero (n : ℤ) :
    sourceSplitting.shortExact.δ (n + 1) n (by rfl) = 0 ∧
      (sourceSplitting.map (F.mapHomologicalComplex (ComplexShape.down ℤ))).shortExact.δ
        (n + 1) n (by rfl) = 0 :=
  ⟨ordinarySplitSequence_connecting_zero sourceSplitting (n + 1) n (by rfl),
    ordinarySplitSequence_mapped_connecting_zero sourceSplitting F (n + 1) n (by rfl)⟩

/-- **The actual native homology zero-complex coefficient sequences are short exact.**
For original \(S\), native term splittings \(s_A,s_B\), and the actual
degreewise source homology splittings, both \(F(H^0(S))\) and \(H^0(F(S))\)
are short exact. The published canonical complex coefficient comparisons are reused.

Source: derived here. -/
theorem actual_native_zero_sequences_shortExact :
    ((nativeHomologyZeroSequence S).map
        (F.mapHomologicalComplex (ComplexShape.down ℤ))).ShortExact ∧
      (nativeHomologyZeroSequence
        (S.map (F.mapHomologicalComplex (ComplexShape.down ℤ)))).ShortExact :=
  nativeHomologyZeroSequence_coefficients_shortExact S sA sB sA
    (fun i => ordinaryHomologySequenceSplitting sourceSplitting i) F

end MathlibExtTest.TensorMatrixSplitHomologySequence
