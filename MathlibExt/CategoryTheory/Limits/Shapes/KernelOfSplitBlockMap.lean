/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Kernels of split block comparisons

Let `C` be preadditive with binary biproducts. Choose object-coordinate
isomorphisms `eA : A ≅ I` and `eB : B ≅ J`, a morphism `g : I ⟶ J`, and
a map `m : A ⊞ Z ⟶ B ⊞ Z` that is the identity on the second inclusion.
The maps `k=(fst ≫ eA.hom,m)` and `f=(g,-fst ≫ eB.hom)` form a kernel
whenever their composite is zero.

The second-to-second component of `m` is the identity; its other component
may contain an arbitrary off-diagonal term. The proof keeps that term and
constructs an actual left inverse of `k`. The same inverse lifts every map
killed by `f`, proving the kernel universal property.

The carrier and morphism universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- **The actual kernel of a split block comparison.**

**Hypotheses.** In a preadditive category `C` with binary biproducts, take
objects `A,B,I,J,Z`, structural coordinate Isos `eA : A ≅ I` and `eB : B ≅ J`,
a morphism `g : I ⟶ J`, and `m : A ⊞ Z ⟶ B ⊞ Z`. Assume that `m` sends
the second inclusion to the second inclusion. Define
\(k=(\mathrm{fst};e_A,m):A\oplus Z\to I\oplus(B\oplus Z)\)
and \(f=(g,-\mathrm{fst};e_B):I\oplus(B\oplus Z)\to J\),
and assume \(f\circ k=0\). Here semicolons denote the native order
of morphism composition in the displayed matrix entries.

The actual fork with inclusion \(k\) is a kernel of \(f\). Writing
\(t=\mathrm{snd}\circ m\circ\mathrm{inl}:A\to Z\), the proof
constructs the retraction
\(r=(e_A^{-1}\circ\mathrm{fst},\mathrm{snd}\circ\mathrm{snd}
-t\circ e_A^{-1}\circ\mathrm{fst})\). It proves \(r\circ k=1\)
and \(k\circ r\circ\lambda=\lambda\) whenever \(f\circ\lambda=0\).
The off-diagonal term `t` is retained; no kernel Isomorphism is assumed.

Source: derived here. -/
def kernelOfSplitBlockMap {A B I J Z : C} (eA : A ≅ I) (eB : B ≅ J)
    (g : I ⟶ J) (m : A ⊞ Z ⟶ B ⊞ Z)
    (hm : (biprod.inr : Z ⟶ A ⊞ Z) ≫ m = biprod.inr)
    (hzero : biprod.lift (biprod.fst ≫ eA.hom) m ≫
      biprod.desc g (-(biprod.fst ≫ eB.hom)) = 0) :
    IsLimit (KernelFork.ofι (biprod.lift (biprod.fst ≫ eA.hom) m) hzero) := by
  let k : A ⊞ Z ⟶ I ⊞ (B ⊞ Z) := biprod.lift (biprod.fst ≫ eA.hom) m
  let f : I ⊞ (B ⊞ Z) ⟶ J := biprod.desc g (-(biprod.fst ≫ eB.hom))
  let t : A ⟶ Z := biprod.inl ≫ m ≫ biprod.snd
  let r : I ⊞ (B ⊞ Z) ⟶ A ⊞ Z :=
    biprod.lift (biprod.fst ≫ eA.inv)
      (biprod.snd ≫ biprod.snd - biprod.fst ≫ eA.inv ≫ t)
  have hmz : m ≫ biprod.snd = biprod.fst ≫ t + biprod.snd := by
    apply biprod.hom_ext'
    · simp [t, Category.assoc, Preadditive.comp_add]
    · simpa [Category.assoc, Preadditive.comp_add] using
        congrArg (fun v : Z ⟶ B ⊞ Z => v ≫ biprod.snd) hm
  have hkr : k ≫ r = 𝟙 (A ⊞ Z) := by
    apply biprod.hom_ext
    · simp [k, r, Category.assoc]
    · have hs : k ≫ r ≫ (biprod.snd : A ⊞ Z ⟶ Z) = biprod.snd := by
        calc
          _ = m ≫ biprod.snd - (biprod.fst ≫ t) := by
            simp [k, r, Category.assoc, Preadditive.comp_sub]
          _ = (biprod.fst ≫ t + biprod.snd) - (biprod.fst ≫ t) := by rw [hmz]
          _ = biprod.snd := add_sub_cancel_left _ _
      simpa only [Category.assoc, Category.id_comp] using hs
  have hkb : m ≫ biprod.fst ≫ eB.hom =
      (biprod.fst : A ⊞ Z ⟶ A) ≫ eA.hom ≫ g := by
    have hz : ((biprod.fst : A ⊞ Z ⟶ A) ≫ eA.hom ≫ g) -
        (m ≫ biprod.fst ≫ eB.hom) = 0 := by
      simpa [k, f, Category.assoc, sub_eq_add_neg] using hzero
    exact (sub_eq_zero.mp hz).symm
  change IsLimit (KernelFork.ofι k hzero)
  refine Fork.IsLimit.mk _ (fun s => s.ι ≫ r) ?_ ?_
  · intro s
    apply biprod.hom_ext
    · simp [k, r, Category.assoc]
    · apply biprod.hom_ext
      · have hsb : s.ι ≫ biprod.snd ≫ biprod.fst ≫ eB.hom =
            s.ι ≫ biprod.fst ≫ g := by
          have hz : (s.ι ≫ biprod.fst ≫ g) -
              (s.ι ≫ biprod.snd ≫ biprod.fst ≫ eB.hom) = 0 := by
            simpa [f, Category.assoc, sub_eq_add_neg] using s.condition
          exact (sub_eq_zero.mp hz).symm
        apply (cancel_mono eB.hom).mp
        calc
          _ = s.ι ≫ r ≫ (m ≫ biprod.fst ≫ eB.hom) := by
            simp [k, Category.assoc]
          _ = s.ι ≫ r ≫ ((biprod.fst : A ⊞ Z ⟶ A) ≫ eA.hom ≫ g) :=
            congrArg (fun v => s.ι ≫ r ≫ v) hkb
          _ = s.ι ≫ biprod.fst ≫ g := by simp [r, Category.assoc]
          _ = (s.ι ≫ biprod.snd ≫ biprod.fst) ≫ eB.hom := by
            simpa only [Category.assoc] using hsb.symm
      · calc
          _ = s.ι ≫ r ≫ (m ≫ biprod.snd) := by simp [k, Category.assoc]
          _ = s.ι ≫ r ≫ (biprod.fst ≫ t + biprod.snd) :=
            congrArg (fun v => s.ι ≫ r ≫ v) hmz
          _ = (s.ι ≫ biprod.fst ≫ eA.inv ≫ t) +
              ((s.ι ≫ biprod.snd ≫ biprod.snd) -
                (s.ι ≫ biprod.fst ≫ eA.inv ≫ t)) := by
            simp [r, Category.assoc, Preadditive.comp_add, Preadditive.comp_sub]
          _ = s.ι ≫ biprod.snd ≫ biprod.snd := by
            rw [← add_sub_assoc, add_sub_cancel_left]
  · intro s l hl
    calc
      l = l ≫ 𝟙 (A ⊞ Z) := (Category.comp_id l).symm
      _ = l ≫ (k ≫ r) := congrArg (fun v => l ≫ v) hkr.symm
      _ = (l ≫ k) ≫ r := (Category.assoc _ _ _).symm
      _ = s.ι ≫ r := congrArg (fun v => v ≫ r) hl

end CategoryTheory.Limits
