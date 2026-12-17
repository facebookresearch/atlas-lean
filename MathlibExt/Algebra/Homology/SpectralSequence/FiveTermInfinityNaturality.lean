/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFiveTermPageThree
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartNaturality

/-!
# Naturality of the genuine low-degree infinity comparison

The original infinity map commutes with restart, the pointwise zero-tail
comparison and the original finite-page arithmetic chart. This proves
naturality of the low-degree five-term infinity-to-third-page comparison
without replacing the infinity family or supplying a target comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {A : Type u} [Category.{v} A] [Abelian A]
  [LocallySmall.{v} A] [WellPowered.{v} A] [HasWidePullbacks.{v} A] [HasCoproducts.{v} A]

section General

variable {K : Type w} {c : ℤ → ComplexShape K} {r₀ : ℤ}
  {E F : SpectralSequence A c r₀}

/-- **Pointwise zero-tail comparison naturality.** The original infinity
map commutes with the composite restart, zero-differential and arithmetic
comparison at \(r_0+N\). The inputs are actual incoming and outgoing zero
differentials after that restart.

Source: derived here. -/
@[reassoc]
theorem nativeRestartZeroTailInfinityComparison_naturality
    (φ : E ⟶ F) (pq : K) (N : ℕ)
    (hInE : ∀ (k : ℕ) (i : K), ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
      ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).d i pq = 0)
    (hOutE : ∀ (k : ℕ) (j : K), ((E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
      ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).d pq j = 0)
    (hInF : ∀ (k : ℕ) (i : K), ((F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
      ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).d i pq = 0)
    (hOutF : ∀ (k : ℕ) (j : K), ((F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)).page
      ((r₀ + (N : ℤ)) + (k : ℤ)) (by omega)).d pq j = 0) :
    nativeInfinityMap φ pq ≫
        (nativeInfinityRestrictStartIso F pq N ≪≫
          nativeInfinityIsoOfZeroDifferentials
            (F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq hInF hOutF ≪≫
          nativeRestartPageXIso F pq N 0).hom =
      (nativeInfinityRestrictStartIso E pq N ≪≫
          nativeInfinityIsoOfZeroDifferentials
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) pq hInE hOutE ≪≫
          nativeRestartPageXIso E pq N 0).hom ≫
        (φ.hom (r₀ + (N : ℤ)) (by omega)).f pq := by
  let ER := E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  let FR := F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)
  let ψ := restrictStartMap (r₁ := r₀ + (N : ℤ)) φ (by omega)
  let eE := nativeInfinityRestrictStartIso E pq N
  let eF := nativeInfinityRestrictStartIso F pq N
  let zE := nativeInfinityIsoOfZeroDifferentials ER pq hInE hOutE
  let zF := nativeInfinityIsoOfZeroDifferentials FR pq hInF hOutF
  let pE := nativeRestartPageXIso E pq N 0
  let pF := nativeRestartPageXIso F pq N 0
  have h₁ : nativeInfinityMap φ pq ≫ eF.hom = eE.hom ≫ nativeInfinityMap ψ pq :=
    nativeInfinityRestrictStartIso_naturality φ pq N
  have h₂ : nativeInfinityMap ψ pq ≫ zF.hom =
      zE.hom ≫ (ψ.hom ((r₀ + (N : ℤ)) + (0 : ℕ)) (by omega)).f pq :=
    nativeInfinityIsoOfZeroDifferentials_naturality ER pq hInE hOutE ψ hInF hOutF
  have h₃ : (ψ.hom ((r₀ + (N : ℤ)) + (0 : ℕ)) (by omega)).f pq ≫ pF.hom =
      pE.hom ≫ (φ.hom (r₀ + (N : ℤ)) (by omega)).f pq :=
    nativeRestartInitialPageXIso_naturality φ pq N
  change nativeInfinityMap φ pq ≫ (eF ≪≫ zF ≪≫ pF).hom =
    (eE ≪≫ zE ≪≫ pE).hom ≫ (φ.hom (r₀ + (N : ℤ)) (by omega)).f pq
  calc
    _ = (nativeInfinityMap φ pq ≫ eF.hom) ≫ zF.hom ≫ pF.hom := by
      simp only [Iso.trans_hom, Category.assoc]
    _ = (eE.hom ≫ nativeInfinityMap ψ pq) ≫ zF.hom ≫ pF.hom := by rw [h₁]
    _ = eE.hom ≫ (nativeInfinityMap ψ pq ≫ zF.hom) ≫ pF.hom := by
      simp only [Category.assoc]
    _ = eE.hom ≫ (zE.hom ≫
        (ψ.hom ((r₀ + (N : ℤ)) + (0 : ℕ)) (by omega)).f pq) ≫ pF.hom := by rw [h₂]
    _ = eE.hom ≫ zE.hom ≫
        ((ψ.hom ((r₀ + (N : ℤ)) + (0 : ℕ)) (by omega)).f pq ≫ pF.hom) := by
      simp only [Category.assoc]
    _ = eE.hom ≫ zE.hom ≫
        (pE.hom ≫ (φ.hom (r₀ + (N : ℤ)) (by omega)).f pq) := by rw [h₃]
    _ = _ := by simp only [Iso.trans_hom, Category.assoc]

end General

variable {E F : SpectralSequence A integerCohomologicalShape 2}

/-- **Five-term third-page infinity naturality.** First-quadrant support
earns both zero tails in the low-degree rectangle. The same original
infinity map then commutes with the actual third-page comparison.

Source: derived here. -/
@[reassoc]
theorem nativeFiveTermInfinityPageThreeIso_naturality
    (φ : E ⟶ F)
    (hNegE : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hLowE : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((E.page 2 (by decide)).X pq))
    (hNegF : ∀ pq : ℤ × ℤ, pq.1 < 0 → IsZero ((F.page 2 (by decide)).X pq))
    (hLowF : ∀ pq : ℤ × ℤ, pq.2 < 0 → IsZero ((F.page 2 (by decide)).X pq))
    (pq : ℤ × ℤ) (hp : pq.1 < 3) (hq : pq.2 < 2) :
    nativeInfinityMap φ pq ≫ (F.nativeFiveTermInfinityPageThreeIso hNegF hLowF pq hp hq).hom =
      (E.nativeFiveTermInfinityPageThreeIso hNegE hLowE pq hp hq).hom ≫
        (φ.hom 3 (by decide)).f pq := by
  have hInE : ∀ (k : ℕ) (i : ℤ × ℤ), ((E.restrictStart (r₁ := 3) (by decide)).page
      (3 + (k : ℤ)) (by omega)).d i pq = 0 := by
    intro k i
    exact E.nativeFiveTermIncomingTail_zero hNegE pq hp k i
  have hOutE : ∀ (k : ℕ) (j : ℤ × ℤ), ((E.restrictStart (r₁ := 3) (by decide)).page
      (3 + (k : ℤ)) (by omega)).d pq j = 0 := by
    intro k j
    exact E.nativeFiveTermOutgoingTail_zero hLowE pq hq k j
  have hInF : ∀ (k : ℕ) (i : ℤ × ℤ), ((F.restrictStart (r₁ := 3) (by decide)).page
      (3 + (k : ℤ)) (by omega)).d i pq = 0 := by
    intro k i
    exact F.nativeFiveTermIncomingTail_zero hNegF pq hp k i
  have hOutF : ∀ (k : ℕ) (j : ℤ × ℤ), ((F.restrictStart (r₁ := 3) (by decide)).page
      (3 + (k : ℤ)) (by omega)).d pq j = 0 := by
    intro k j
    exact F.nativeFiveTermOutgoingTail_zero hLowF pq hq k j
  simpa only [nativeFiveTermInfinityPageThreeIso] using
    nativeRestartZeroTailInfinityComparison_naturality φ pq 1 hInE hOutE hInF hOutF

end CategoryTheory.SpectralSequence
