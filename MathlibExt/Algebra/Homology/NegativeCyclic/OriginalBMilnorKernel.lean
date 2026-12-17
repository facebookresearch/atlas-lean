/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalBMilnorOrdinaryDegrees
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
meta import Lean.Elab.Tactic.Omega

/-!
# The original B class and the native Milnor kernel

Let $C$ be Abelian with exact countable products. Original closed square-zero mixed cochains
define the completed product $N_{p+1}$, its finite prefixes $P_N$, and the original ordinary map
$B^n:H^{n+2}(K_p)\to H^{n+1}(N_{p+1})$. Write $M_n$ for the native original-point Milnor sequence
of that same prefix tower in degree $n+1$. Its left object is the native Roos term for degree
$n$, its middle object is $H^{n+1}(N_{p+1})$, and its right object is
$\varprojlim_N H^{n+1}(P_N)$.

The sequence is short exact because the original graded prefix sections give the required
degreewise splittings. Therefore a B class has zero image in every finite prefix precisely when
it has a unique lift through the native Milnor left map. This retains the Roos term and does not
identify a zero prefix-limit image with a zero completed cohomology class.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "T" => negativePrefixFunctor K ε (p + 1) hc hs
local notation "c" => negativePrefixCone K ε (p + 1) hc hs
local notation "lc" => negativePrefixConeIsLimit K ε (p + 1) hc hs
local notation "s" => negativePrefixDegreeSection K ε (p + 1) hc hs
local notation "sh" => negativePrefixDegreeSection_comp K ε (p + 1) hc hs
local notation "B" n => originalBOrdinaryHomology K ε p hc hs n
local notation "G" n => originalBOrdinaryMilnorLimit K ε p hc hs n
local notation "b" n N => originalBOrdinaryPrefixHomology K ε p hc hs n N

local instance originalBKernelHomologyLimit (U : ℕᵒᵖ ⥤ C) : HasLimit U :=
  hasLimit_of_sequential_product_and_kernel U

local instance originalBKernelPrefixLimit : HasLimit T :=
  negativePrefixHasLimit K ε (p + 1) hc hs

local notation "M" n =>
  HomologicalComplex.sequentialCochainMilnorOriginal T s sh c lc (n + 1)

/-- **Short exact native Milnor sequence for the original B target.**

For the original completed target and its finite prefix tower, the actual sequence
$0\to M_n^1\xrightarrow{\ell_n}H^{n+1}(N_{p+1})\xrightarrow{g_n}
\varprojlim_NH^{n+1}(P_N)\to0$ is short exact. Its original maps and Roos term are retained.

Source: derived here. -/
theorem originalBOrdinaryMilnor_shortExact (n : ℤ) : (M n).ShortExact :=
  HomologicalComplex.sequentialCochainMilnorOriginal_shortExact T s sh c lc (n + 1)

/-- **Original B has zero Milnor image exactly when every prefix image is zero.**

For $x:X\to H^{n+2}(K_p)$, the equation $G^nx=0$ is equivalent to
$b_N^nx=0$ for every original finite prefix $N$. Here $G^n=g_nB^n$, and
$b_N^n$ is the original B-prefix cohomology map through the native shift readers.

Source: derived here. -/
theorem originalBOrdinaryMilnor_zero_iff_prefix (n : ℤ) {X : C}
    (x : X ⟶ (K p).homology (n + 2)) :
    x ≫ G n = 0 ↔ ∀ N : ℕ, x ≫ b n N = 0 := by
  constructor
  · intro hx N
    have h := congrArg (fun f => f ≫
      limit.π (HomologicalComplex.sequentialCochainHomologyTower T (n + 1)) (op N)) hx
    simpa only [Category.assoc, originalBOrdinaryMilnorLimit_π,
      CategoryTheory.Limits.zero_comp] using h
  · intro hx
    apply limit.hom_ext
    rintro ⟨N⟩
    rw [Category.assoc, originalBOrdinaryMilnorLimit_π, hx,
      CategoryTheory.Limits.zero_comp]

/-- **Canonical native Milnor-left lift of an original B class with zero prefix images.**

For $x:X\to H^{n+2}(K_p)$ satisfying $b_N^nx=0$ for all original prefixes, short exactness
constructs $o_x:X\to M_n^1$ with $\ell_no_x=B^nx$. The lift uses the native kernel property
of $\ell_n$; no projectivity or vanishing of the Roos term is a premise.

Source: derived here. -/
def originalBOrdinaryMilnorObstructionLift (n : ℤ) {X : C}
    (x : X ⟶ (K p).homology (n + 2)) (hx : ∀ N : ℕ, x ≫ b n N = 0) : X ⟶ (M n).X₁ := by
  have hM := originalBOrdinaryMilnor_shortExact K ε p hc hs n
  letI := hM.mono_f
  refine hM.exact.lift (x ≫ B n) ?_
  rw [Category.assoc]
  exact (originalBOrdinaryMilnor_zero_iff_prefix K ε p hc hs n x).2 hx

/-- **The canonical Milnor-left lift retains the original completed B class.**

For the same $x$ with zero original prefix images, the constructed lift satisfies
$\ell_no_x=B^nx$. This is equality in the original completed cohomology object, without
replacing it by the prefix inverse limit.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalBOrdinaryMilnorObstructionLift_f (n : ℤ) {X : C}
    (x : X ⟶ (K p).homology (n + 2)) (hx : ∀ N : ℕ, x ≫ b n N = 0) :
    originalBOrdinaryMilnorObstructionLift K ε p hc hs n x hx ≫ (M n).f = x ≫ B n := by
  dsimp only [originalBOrdinaryMilnorObstructionLift]
  exact ShortComplex.Exact.lift_f _ _ _

/-- **Uniqueness of the native Milnor-left lift.**

For an original B class with zero prefix images, every $y:X\to M_n^1$ satisfying
$\ell_ny=B^nx$ equals the canonical lift $o_x$. The assertion follows from monicity of
the native Milnor left map.

Source: derived here. -/
theorem originalBOrdinaryMilnorObstructionLift_unique (n : ℤ) {X : C}
    (x : X ⟶ (K p).homology (n + 2)) (hx : ∀ N : ℕ, x ≫ b n N = 0)
    (y : X ⟶ (M n).X₁) (hy : y ≫ (M n).f = x ≫ B n) :
    y = originalBOrdinaryMilnorObstructionLift K ε p hc hs n x hx := by
  letI := (originalBOrdinaryMilnor_shortExact K ε p hc hs n).mono_f
  apply (cancel_mono (M n).f).1
  rw [hy, originalBOrdinaryMilnorObstructionLift_f]

/-- **Zero prefix B images are precisely classes in the actual Milnor left image.**

For $x:X\to H^{n+2}(K_p)$, all equations $b_N^nx=0$ hold precisely when there exists
$y:X\to M_n^1$ with $\ell_ny=B^nx$. The native Roos term measures the remaining completed
class; it is not assumed to vanish.

Source: derived here. -/
theorem originalBOrdinaryMilnor_zero_prefix_iff_left_image (n : ℤ) {X : C}
    (x : X ⟶ (K p).homology (n + 2)) :
    (∀ N : ℕ, x ≫ b n N = 0) ↔ ∃ y : X ⟶ (M n).X₁, y ≫ (M n).f = x ≫ B n := by
  constructor
  · intro hx
    exact ⟨originalBOrdinaryMilnorObstructionLift K ε p hc hs n x hx,
      originalBOrdinaryMilnorObstructionLift_f K ε p hc hs n x hx⟩
  · rintro ⟨y, hy⟩
    apply (originalBOrdinaryMilnor_zero_iff_prefix K ε p hc hs n x).1
    rw [originalBOrdinaryMilnorLimit, ← Category.assoc, ← hy, Category.assoc,
      (M n).zero, CategoryTheory.Limits.comp_zero]

/-- **Precomposition of the actual Milnor-left B lift.**

For $u:Y\to X$ and an original class $x$ with zero prefix images, the class $xu$ also has
zero prefix images, and its canonical lift is $o_xu$. The equation concerns the same native
Milnor left map and original B map.

Source: derived here. -/
theorem originalBOrdinaryMilnorObstructionLift_precomp (n : ℤ) {X Y : C}
    (x : X ⟶ (K p).homology (n + 2)) (hx : ∀ N : ℕ, x ≫ b n N = 0) (u : Y ⟶ X) :
    u ≫ originalBOrdinaryMilnorObstructionLift K ε p hc hs n x hx =
      originalBOrdinaryMilnorObstructionLift K ε p hc hs n (u ≫ x)
        (by intro N; simp only [Category.assoc, hx, CategoryTheory.Limits.comp_zero]) := by
  letI := (originalBOrdinaryMilnor_shortExact K ε p hc hs n).mono_f
  apply (cancel_mono (M n).f).1
  simp only [Category.assoc, originalBOrdinaryMilnorObstructionLift_f]

/-- **Additivity of the actual Milnor-left B lift.**

For original classes $x,y:X\to H^{n+2}(K_p)$ with zero prefix images, the class $x+y$ has
the same property and its canonical lift is $o_{x+y}=o_x+o_y$ in the native Roos term.

Source: derived here. -/
theorem originalBOrdinaryMilnorObstructionLift_add (n : ℤ) {X : C}
    (x y : X ⟶ (K p).homology (n + 2))
    (hx : ∀ N : ℕ, x ≫ b n N = 0) (hy : ∀ N : ℕ, y ≫ b n N = 0) :
    originalBOrdinaryMilnorObstructionLift K ε p hc hs n (x + y)
        (by intro N; simp only [Preadditive.add_comp, hx, hy, zero_add]) =
      originalBOrdinaryMilnorObstructionLift K ε p hc hs n x hx +
        originalBOrdinaryMilnorObstructionLift K ε p hc hs n y hy := by
  letI := (originalBOrdinaryMilnor_shortExact K ε p hc hs n).mono_f
  apply (cancel_mono (M n).f).1
  simp only [Preadditive.add_comp, originalBOrdinaryMilnorObstructionLift_f]

/-- **The actual Milnor-left B lift of zero is zero.**

For the original B map, the zero class has zero prefix images and its canonical lift to
$M_n^1$ is zero. This uses the monic native Milnor left map and does not force other lifts to
vanish.

Source: derived here. -/
theorem originalBOrdinaryMilnorObstructionLift_zero (n : ℤ) {X : C} :
    originalBOrdinaryMilnorObstructionLift K ε p hc hs n (0 : X ⟶ (K p).homology (n + 2))
        (by intro N; exact CategoryTheory.Limits.zero_comp) = 0 := by
  letI := (originalBOrdinaryMilnor_shortExact K ε p hc hs n).mono_f
  apply (cancel_mono (M n).f).1
  simp only [originalBOrdinaryMilnorObstructionLift_f, CategoryTheory.Limits.zero_comp]

end CochainComplex.NegativeCyclic
