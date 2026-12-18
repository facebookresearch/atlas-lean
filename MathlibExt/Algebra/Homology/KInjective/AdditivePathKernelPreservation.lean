/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.KInjective.ContractiblePathAugmentation
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Additive images of the actual split path kernels

Every component of the original path augmentation has its constructed section.
An actual kernel of a split epimorphism has an explicit retraction; additive functors
preserve its kernel universal property. The component lifts then assemble into an
actual cochain kernel using their characteristic equations and the cochain differentials.

The target category needs only preadditivity. No global exactness, binary products in
the target, K-injectivity preservation, or replacement-existence claim is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

section ActualPath

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {I J : CochainComplex C ℤ}

/-- Let `C` be independently universe-indexed preadditive with binary biproducts, `D`
preadditive, `F : C ⥤ D` additive, and `g : I ⟶ J` any map of integer-indexed cochain
complexes. Write `f_g : I ⊞ P(J) ⟶ J` for the original signed augmentation and
`κ_g : Cone(g[-1]) ⟶ I ⊞ P(J)` for its actual kernel candidate. For every integer `q`,
the actual additive image of the component remains a kernel:
\(F(\kappa_g^q):F(\mathrm{Cone}(g[-1])^q)\to F((I\boxplus P(J))^q)\)
is the universal kernel of `F(f_g^q)`. The source kernel and the degreewise section are
the constructed ones, and target `D` needs no binary-biproduct or exactness assumption.

Source: derived here from actual component kernels and the published degreewise sections. -/
theorem additiveMappedPathKernelCandidate_isKernel_component
    (F : C ⥤ D) [F.Additive] (g : I ⟶ J) (q : ℤ) :
    IsLimit (KernelFork.ofι (F.map ((injectiveModelKernelCandidate g).f q)) (by
      rw [← F.map_comp]
      have hq : (injectiveModelKernelCandidate g).f q ≫ (injectiveModelFibration g).f q = 0 :=
        congrArg (fun v : mappingCone (g⟦(-1 : ℤ)⟧') ⟶ J => v.f q)
          (injectiveModelKernelCandidate_comp g)
      rw [hq]
      exact F.map_zero) : KernelFork (F.map ((injectiveModelFibration g).f q))) := by
  let K := (mappingCone (g⟦(-1 : ℤ)⟧')).X q
  let A := (I ⊞ injectiveModelPath J).X q
  let B := J.X q
  let κ := (injectiveModelKernelCandidate g).f q
  let f := (injectiveModelFibration g).f q
  have hzero : κ ≫ f = 0 :=
    congrArg (fun v : mappingCone (g⟦(-1 : ℤ)⟧') ⟶ J => v.f q)
      (injectiveModelKernelCandidate_comp g)
  let hκ := injectiveModelKernelCandidate_isKernel_component g q
  let s := injectiveModelFibrationSection g q
  have hs : s ≫ f = 𝟙 B := injectiveModelFibrationSection_comp g q
  have hz : (𝟙 A - f ≫ s) ≫ f = 0 := by
    simp [Preadditive.sub_comp, Category.assoc, hs]
  let r := hκ.lift (KernelFork.ofι (𝟙 A - f ≫ s) hz)
  have hrκ : r ≫ κ = 𝟙 A - f ≫ s := Fork.IsLimit.lift_ι hκ _
  have hκr : κ ≫ r = 𝟙 K := by
    apply Fork.IsLimit.hom_ext hκ
    calc
      (κ ≫ r) ≫ κ = κ ≫ (r ≫ κ) := Category.assoc _ _ _
      _ = κ ≫ (𝟙 A - f ≫ s) := congrArg (fun t => κ ≫ t) hrκ
      _ = κ := by simp [Preadditive.comp_sub, Category.assoc, hzero]
      _ = 𝟙 K ≫ κ := (Category.id_comp κ).symm
  have hFκr : F.map κ ≫ F.map r = 𝟙 (F.obj K) := by
    rw [← F.map_comp, hκr, F.map_id]
  have hFrκ : F.map r ≫ F.map κ = 𝟙 (F.obj A) - F.map f ≫ F.map s := by
    rw [← F.map_comp, hrκ]
    simp
  refine Fork.IsLimit.mk _ (fun t => t.ι ≫ F.map r) ?_ ?_
  · intro t
    have ht : t.ι ≫ F.map f = 0 := by simpa using t.condition
    calc
      (t.ι ≫ F.map r) ≫ F.map κ = t.ι ≫ (F.map r ≫ F.map κ) :=
        Category.assoc _ _ _
      _ = t.ι ≫ (𝟙 (F.obj A) - F.map f ≫ F.map s) :=
        congrArg (fun a => t.ι ≫ a) hFrκ
      _ = t.ι ≫ 𝟙 (F.obj A) - t.ι ≫ (F.map f ≫ F.map s) :=
        Preadditive.comp_sub _ _ _
      _ = t.ι - (t.ι ≫ F.map f) ≫ F.map s := by
        rw [Category.comp_id, Category.assoc]
      _ = t.ι := by rw [ht]; simp
  · intro t a ha
    calc
      a = (a ≫ F.map κ) ≫ F.map r := by
        rw [Category.assoc, hFκr, Category.comp_id]
      _ = t.ι ≫ F.map r := congrArg (fun b => b ≫ F.map r) ha

/-- Let `C` be preadditive with binary biproducts, `D` independently preadditive, and
`F : C ⥤ D` additive. For any unbounded cochain map `g : I ⟶ J`, let `f_g,κ_g` be the
original constructed augmentation and signed kernel candidate, and let `H_F` be the
actual cochain reader induced by `F`. The actual cochain map
\(H_F(\kappa_g):H_F(\mathrm{Cone}(g[-1]))\to H_F(I\boxplus P(J))\)
is the universal kernel of `H_F(f_g)`. Component lifts are proved compatible with every
differential by their original kernel equations. Neither global kernel preservation
by `F` nor a target kernel isomorphism is supplied as an input.

Source: derived here by assembling the constructed additive component-kernel lifts. -/
def additiveMappedPathKernelCandidate_isKernel (F : C ⥤ D) [F.Additive] (g : I ⟶ J) :
    IsLimit (KernelFork.ofι
      ((F.mapHomologicalComplex (.up ℤ)).map (injectiveModelKernelCandidate g)) (by
        rw [← (F.mapHomologicalComplex (.up ℤ)).map_comp, injectiveModelKernelCandidate_comp]
        ext q
        exact F.map_zero) :
      KernelFork ((F.mapHomologicalComplex (.up ℤ)).map (injectiveModelFibration g))) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let K := H.obj (mappingCone (g⟦(-1 : ℤ)⟧'))
  let A := H.obj (I ⊞ injectiveModelPath J)
  let B := H.obj J
  let κ := H.map (injectiveModelKernelCandidate g)
  let f := H.map (injectiveModelFibration g)
  have hzero : κ ≫ f = 0 := by
    rw [← H.map_comp, injectiveModelKernelCandidate_comp]
    ext q
    exact F.map_zero
  have hc (q : ℤ) : IsLimit
      (KernelFork.ofι (κ.f q) (show κ.f q ≫ f.f q = 0 from
        congrArg (fun v : K ⟶ B => v.f q) hzero) : KernelFork (f.f q)) :=
    additiveMappedPathKernelCandidate_isKernel_component F g q
  let sq (s : KernelFork f) (q : ℤ) : KernelFork (f.f q) :=
    KernelFork.ofι (s.ι.f q) (by
      have hs : s.ι ≫ f = 0 := by simpa using s.condition
      exact congrArg (fun v : s.pt ⟶ B => v.f q) hs)
  let liftPoint (s : KernelFork f) (q : ℤ) := (hc q).lift (sq s q)
  have hlift (s : KernelFork f) (q : ℤ) : liftPoint s q ≫ κ.f q = s.ι.f q :=
    Fork.IsLimit.lift_ι (hc q) (sq s q)
  have hmono (q : ℤ) : Mono (κ.f q) := by
    constructor
    intro Z a b hab
    apply Fork.IsLimit.hom_ext (hc q)
    exact hab
  let lift (s : KernelFork f) : s.pt ⟶ K :=
    { f := fun q => liftPoint s q
      comm' := by
        intro i j _
        letI : Mono (κ.f j) := hmono j
        apply (cancel_mono (κ.f j)).1
        calc
          (liftPoint s i ≫ K.d i j) ≫ κ.f j =
              liftPoint s i ≫ (K.d i j ≫ κ.f j) := Category.assoc _ _ _
          _ = liftPoint s i ≫ (κ.f i ≫ A.d i j) :=
            congrArg (fun t => liftPoint s i ≫ t) (κ.comm i j).symm
          _ = (liftPoint s i ≫ κ.f i) ≫ A.d i j := (Category.assoc _ _ _).symm
          _ = s.ι.f i ≫ A.d i j := congrArg (fun t => t ≫ A.d i j) (hlift s i)
          _ = s.pt.d i j ≫ s.ι.f j := s.ι.comm i j
          _ = s.pt.d i j ≫ (liftPoint s j ≫ κ.f j) :=
            congrArg (fun t => s.pt.d i j ≫ t) (hlift s j).symm
          _ = (s.pt.d i j ≫ liftPoint s j) ≫ κ.f j := (Category.assoc _ _ _).symm }
  refine Fork.IsLimit.mk _ lift ?_ ?_
  · intro s
    ext q
    exact hlift s q
  · intro s a ha
    ext q
    apply Fork.IsLimit.hom_ext (hc q)
    calc
      a.f q ≫ κ.f q = s.ι.f q := congrArg (fun v : s.pt ⟶ A => v.f q) ha
      _ = liftPoint s q ≫ κ.f q := (hlift s q).symm

end ActualPath

end CategoryTheory.Functor
