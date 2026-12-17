/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftCoefficientTower
public import MathlibExt.Algebra.Homology.GradedMixedCochainModels
meta import Lean.Elab.Tactic.Omega

/-!
# Actual two-term mixed weights of the direct-sum shift

Let $k$ be a commutative ring, $V=\bigoplus_{j\ge0}k$, and
$s(e_j)=e_{j+1}$. The weight $w$ has its lower copy of $V$ in degree
$-2w-1$ for $w\ge0$, and its upper copy in degree $-2w$ for $w>0$.
Every other term is zero. The internal differential is $s$ from lower to
upper; the mixed map is $-1$ from the lower term of weight $w$ to the
upper term of weight $w+1$.

The terms are actual submodules of $V$, so the zero terms and both maps
use native module operations. The internal differential squares to zero,
the mixed map is closed in the native Hom complex, and its square is zero.
The omitted upper term at weight zero is part of this construction.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Supported degrees of the original two-term weight.**

The term in degree $n$ of weight $w$ is supported precisely when
$(w\ge0\land n=-2w-1)$ or $(w>0\land n=-2w)$. In particular,
weight zero has its lower term and no upper term.

Source: derived here. -/
def directSumShiftWeightSupported (w n : ℤ) : Prop :=
  (0 ≤ w ∧ n = -2 * w - 1) ∨ (0 < w ∧ n = -2 * w)

/-- **Actual submodule of a supported weight term.**

For $V=\mathbb N\to_0k$, the term submodule is $V$ in each of the two
supported degrees and $0$ in every other degree. The zero module is
realized as the bottom submodule of the same coefficient module.

Source: derived here. -/
def directSumShiftWeightSubmodule (w n : ℤ) : Submodule k (ℕ →₀ k) :=
  if directSumShiftWeightSupported w n then ⊤ else ⊥

/-- **Underlying coefficient criterion for the original weight term.**

A vector $x\in V$ belongs to the weight-$w$, degree-$n$ term exactly when
that degree is supported or $x=0$.

Source: derived here. -/
theorem directSumShiftWeight_mem (w n : ℤ) (x : ℕ →₀ k) :
    x ∈ directSumShiftWeightSubmodule k w n ↔
      directSumShiftWeightSupported w n ∨ x = 0 := by
  classical
  by_cases h : directSumShiftWeightSupported w n
  · simp [directSumShiftWeightSubmodule, h]
  · simp [directSumShiftWeightSubmodule, h]

/-- **Native module object in an original weight and degree.**

The object $K_w^n$ is the native module category object of the supported
submodule above. This specifies every weight, including negative weights,
and every cochain degree.

Source: derived here. -/
def directSumShiftWeightTerm (w n : ℤ) : ModuleCat.{u} k :=
  ModuleCat.of k (directSumShiftWeightSubmodule k w n)

/-- **Vanishing coefficient of an unsupported weight term.**

If degree $n$ is outside the two supported degrees of weight $w$, every
vector in the actual term $K_w^n$ has underlying coefficient zero.

Source: derived here. -/
theorem directSumShiftWeightTerm_val_zero (w n : ℤ)
    (h : ¬ directSumShiftWeightSupported w n)
    (x : directSumShiftWeightSubmodule k w n) : (x : ℕ →₀ k) = 0 := by
  exact (directSumShiftWeight_mem k w n x.val).1 x.property |>.resolve_left h

/-- **Actual internal differential on the supported submodules.**

For $w>0$ and $n=-2w-1$, the map $d_w^n:K_w^n\to K_w^{n+1}$ is
$s$. In all other degrees it is zero. Thus the lower term of weight zero
has zero internal differential.

Source: derived here. -/
def directSumShiftWeightDifferentialLinear (w n : ℤ) :
    directSumShiftWeightSubmodule k w n →ₗ[k]
      directSumShiftWeightSubmodule k w (n + 1) where
  toFun x := ⟨if h : 0 < w ∧ n = -2 * w - 1 then
      directSumCoefficientShift k x.val else 0, by
    apply (directSumShiftWeight_mem k w (n + 1) _).2
    by_cases h : 0 < w ∧ n = -2 * w - 1
    · left
      exact Or.inr ⟨h.1, by omega⟩
    · right
      simp only [if_neg h]⟩
  map_add' x y := by
    apply Subtype.ext
    by_cases h : 0 < w ∧ n = -2 * w - 1
    · simp [h]
    · simp [h]
  map_smul' a x := by
    apply Subtype.ext
    by_cases h : 0 < w ∧ n = -2 * w - 1
    · simp [h]
    · simp [h]

/-- **Underlying original internal differential formula.**

For a supported vector $x$, its underlying differential is $sx$ when
$w>0$ and $n=-2w-1$, and is zero otherwise.

Source: derived here. -/
theorem directSumShiftWeightDifferentialLinear_val (w n : ℤ)
    (x : directSumShiftWeightSubmodule k w n) :
    ((directSumShiftWeightDifferentialLinear k w n x :
        directSumShiftWeightSubmodule k w (n + 1)) : ℕ →₀ k) =
      if 0 < w ∧ n = -2 * w - 1 then directSumCoefficientShift k x.val else 0 := rfl

/-- **Square-zero of the actual internal differential.**

The composite $d_w^{n+1}d_w^n$ is zero: a nonzero first differential lands
in the upper term, where the second differential is zero.

Source: derived here. -/
theorem directSumShiftWeightDifferentialLinear_square (w n : ℤ)
    (x : directSumShiftWeightSubmodule k w n) :
    directSumShiftWeightDifferentialLinear k w (n + 1)
      (directSumShiftWeightDifferentialLinear k w n x) = 0 := by
  apply Subtype.ext
  by_cases h : 0 < w ∧ n = -2 * w - 1
  · have h' : ¬ (0 < w ∧ n + 1 = -2 * w - 1) := by omega
    simp only [directSumShiftWeightDifferentialLinear_val, if_neg h']
    rfl
  · simp only [directSumShiftWeightDifferentialLinear_val, if_neg h]
    split_ifs <;> simp

/-- **Native cochain differential of the original weight.**

The morphism $d_w^n$ is the native module morphism of the actual supported
linear differential. Its source and target are the original adjacent terms.

Source: derived here. -/
def directSumShiftWeightDifferential (w n : ℤ) :
    directSumShiftWeightTerm k w n ⟶ directSumShiftWeightTerm k w (n + 1) :=
  ModuleCat.ofHom (directSumShiftWeightDifferentialLinear k w n)

/-- **Actual original two-term weight complex.**

The native complex $K_w$ has terms $K_w^n$ and adjacent differential
$d_w^n$. The proof of $d_w^{n+1}d_w^n=0$ uses the actual supported
linear maps, with no homology or model comparison supplied as input.

Source: derived here. -/
def directSumShiftWeightComplex (w : ℤ) : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (directSumShiftWeightTerm k w)
    (directSumShiftWeightDifferential k w) (fun n => by
      ext x
      exact directSumShiftWeightDifferentialLinear_square k w n x)

/-- **Original adjacent differential in the native weight complex.**

The actual native differential $K_w^n\to K_w^{n+1}$ is exactly the
supported module map $d_w^n$ above.

Source: derived here. -/
@[simp]
theorem directSumShiftWeightComplex_d (w n : ℤ) :
    (directSumShiftWeightComplex k w).d n (n + 1) =
      directSumShiftWeightDifferential k w n :=
  CochainComplex.of_d _ _ _ n

/-- **Actual mixed linear map between original weight terms.**

For $w\ge0$ and $n=-2w-1$, the degree-minus-one map
$\epsilon_w^n:K_w^n\to K_{w+1}^{n-1}$ is $-1$. It is zero on
all other terms. Its nonzero image lies in the upper term of weight $w+1$.

Source: derived here. -/
def directSumShiftWeightMixedLinear (w n : ℤ) :
    directSumShiftWeightSubmodule k w n →ₗ[k]
      directSumShiftWeightSubmodule k (w + 1) (n - 1) where
  toFun x := ⟨if h : 0 ≤ w ∧ n = -2 * w - 1 then -x.val else 0, by
    apply (directSumShiftWeight_mem k (w + 1) (n - 1) _).2
    by_cases h : 0 ≤ w ∧ n = -2 * w - 1
    · left
      exact Or.inr ⟨by omega, by omega⟩
    · right
      simp only [if_neg h]⟩
  map_add' x y := by
    apply Subtype.ext
    by_cases h : 0 ≤ w ∧ n = -2 * w - 1
    · simp [h, neg_add]
    · simp [h]
  map_smul' a x := by
    apply Subtype.ext
    by_cases h : 0 ≤ w ∧ n = -2 * w - 1
    · simp [h]
    · simp [h]

/-- **Original coefficient formula for the mixed map.**

The underlying coefficient of $\epsilon_w^n(x)$ is $-x$ for the lower
term of a nonnegative weight and is zero in every other degree.

Source: derived here. -/
theorem directSumShiftWeightMixedLinear_val (w n : ℤ)
    (x : directSumShiftWeightSubmodule k w n) :
    ((directSumShiftWeightMixedLinear k w n x :
        directSumShiftWeightSubmodule k (w + 1) (n - 1)) : ℕ →₀ k) =
      if 0 ≤ w ∧ n = -2 * w - 1 then -x.val else 0 := rfl

/-- **Internal differential after the original mixed map is zero.**

The mixed map lands in an upper term, so
$d_{w+1}^{n-1}\epsilon_w^n=0$ on the actual supported coefficient modules.

Source: derived here. -/
theorem directSumShiftWeightMixedLinear_then_d (w n : ℤ)
    (x : directSumShiftWeightSubmodule k w n) :
    directSumShiftWeightDifferentialLinear k (w + 1) (n - 1)
      (directSumShiftWeightMixedLinear k w n x) = 0 := by
  apply Subtype.ext
  by_cases h : 0 ≤ w ∧ n = -2 * w - 1
  · have h' : ¬ (0 < w + 1 ∧ n - 1 = -2 * (w + 1) - 1) := by omega
    simp only [directSumShiftWeightDifferentialLinear_val, if_neg h']
    rfl
  · simp only [directSumShiftWeightDifferentialLinear_val,
      directSumShiftWeightMixedLinear_val, if_neg h]
    split_ifs <;> simp

/-- **Original mixed map after the internal differential is zero.**

The internal differential lands in an upper term, so
$\epsilon_w^{n+1}d_w^n=0$ on the actual supported coefficient modules.

Source: derived here. -/
theorem directSumShiftWeight_d_then_MixedLinear (w n : ℤ)
    (x : directSumShiftWeightSubmodule k w n) :
    directSumShiftWeightMixedLinear k w (n + 1)
      (directSumShiftWeightDifferentialLinear k w n x) = 0 := by
  apply Subtype.ext
  by_cases h : 0 < w ∧ n = -2 * w - 1
  · have h' : ¬ (0 ≤ w ∧ n + 1 = -2 * w - 1) := by omega
    simp only [directSumShiftWeightMixedLinear_val, if_neg h']
    rfl
  · simp only [directSumShiftWeightMixedLinear_val,
      directSumShiftWeightDifferentialLinear_val, if_neg h]
    split_ifs <;> simp

/-- **Square-zero of the original mixed linear map.**

The image of $\epsilon_w$ is an upper term, so the next mixed map is
zero: $\epsilon_{w+1}^{n-1}\epsilon_w^n=0$.

Source: derived here. -/
theorem directSumShiftWeightMixedLinear_square (w n : ℤ)
    (x : directSumShiftWeightSubmodule k w n) :
    directSumShiftWeightMixedLinear k (w + 1) (n - 1)
      (directSumShiftWeightMixedLinear k w n x) = 0 := by
  apply Subtype.ext
  by_cases h : 0 ≤ w ∧ n = -2 * w - 1
  · have h' : ¬ (0 ≤ w + 1 ∧ n - 1 = -2 * (w + 1) - 1) := by omega
    simp only [directSumShiftWeightMixedLinear_val, if_neg h']
    rfl
  · simp only [directSumShiftWeightMixedLinear_val, if_neg h]
    split_ifs <;> simp

/-- **Actual degree-minus-one mixed cochain of the original weights.**

The native Hom-complex cochain $\epsilon_w:K_w\to K_{w+1}$ has degree
$-1$ and uses the original linear mixed map at each degree. The only
transport changes $n-1$ to the equal target degree specified by the cochain.

Source: derived here. -/
def directSumShiftWeightEpsilon (w : ℤ) :
    Cochain (directSumShiftWeightComplex k w)
      (directSumShiftWeightComplex k (w + 1)) (-1) :=
  Cochain.mk (fun n m h =>
    ModuleCat.ofHom (directSumShiftWeightMixedLinear k w n) ≫
      eqToHom (by
        have hm : n - 1 = m := by omega
        rw [hm]))

/-- **Original component of the actual mixed cochain.**

The component $\epsilon_w^n:K_w^n\to K_{w+1}^{n-1}$ is exactly the
native module morphism of the original mixed linear map.

Source: derived here. -/
@[simp]
theorem directSumShiftWeightEpsilon_v (w n : ℤ) :
    (directSumShiftWeightEpsilon k w).v n (n - 1) (by omega) =
      ModuleCat.ofHom (directSumShiftWeightMixedLinear k w n) := by
  simp [directSumShiftWeightEpsilon]

/-- **Closedness of the actual mixed cochain.**

In the native Hom-complex sign convention, the degree-minus-one mixed
cochain satisfies $\delta\epsilon_w=\epsilon_wd_{w+1}+d_w\epsilon_w=0$.
Both summands vanish separately on the original supported terms.

Source: derived here. -/
theorem directSumShiftWeightEpsilon_closed (w : ℤ) :
    δ (-1) 0 (directSumShiftWeightEpsilon k w) = 0 := by
  apply Cochain.ext
  intro n m h
  have hm : n = m := by omega
  subst m
  rw [δ_v (-1) 0 (by omega) _ n n h (n - 1) (n + 1) rfl rfl]
  have h₁' : (directSumShiftWeightEpsilon k w).v n (n - 1) (by omega) ≫
      (directSumShiftWeightComplex k (w + 1)).d (n - 1) ((n - 1) + 1) = 0 := by
    rw [directSumShiftWeightComplex_d, directSumShiftWeightEpsilon_v]
    ext x
    exact directSumShiftWeightMixedLinear_then_d k w n x
  have h₁ : (directSumShiftWeightEpsilon k w).v n (n - 1) (by omega) ≫
      (directSumShiftWeightComplex k (w + 1)).d (n - 1) n = 0 := by
    simpa only [sub_add_cancel] using h₁'
  have h₂' : (directSumShiftWeightComplex k w).d n (n + 1) ≫
      (directSumShiftWeightEpsilon k w).v (n + 1) ((n + 1) - 1) (by omega) = 0 := by
    rw [directSumShiftWeightEpsilon_v, directSumShiftWeightComplex_d]
    ext x
    exact directSumShiftWeight_d_then_MixedLinear k w n x
  have h₂ : (directSumShiftWeightComplex k w).d n (n + 1) ≫
      (directSumShiftWeightEpsilon k w).v (n + 1) n (by omega) = 0 := by
    simpa only [add_sub_cancel_right] using h₂'
  rw [h₁, h₂]
  simp

/-- **Square-zero of the actual mixed cochain.**

The native composition of the two consecutive degree-minus-one cochains
satisfies $\epsilon_{w+1}\epsilon_w=0$, using the same weight indices and
original supported terms.

Source: derived here. -/
theorem directSumShiftWeightEpsilon_square (w : ℤ) :
    (directSumShiftWeightEpsilon k w).comp (directSumShiftWeightEpsilon k (w + 1))
      (show (-1 : ℤ) + -1 = -2 by omega) = 0 := by
  apply Cochain.ext
  intro n m h
  have hm : n - 2 = m := by omega
  subst m
  rw [Cochain.comp_v _ _ _ n (n - 1) (n - 2) (by omega) (by omega)]
  have hz : (directSumShiftWeightEpsilon k w).v n (n - 1) (by omega) ≫
      (directSumShiftWeightEpsilon k (w + 1)).v (n - 1) ((n - 1) - 1) (by omega) = 0 := by
    rw [directSumShiftWeightEpsilon_v, directSumShiftWeightEpsilon_v]
    ext x
    exact directSumShiftWeightMixedLinear_square k w n x
  simpa only [sub_sub] using hz

/-- **Actual original graded mixed complex of the direct-sum shift.**

The graded mixed complex has the original two-term complexes $K_w$,
the mixed maps $-1$, and the proven native closedness and square-zero laws.
No finite-window homology, completed invariant, or kernel class is an input.

Source: derived here. -/
def directSumShiftGradedMixed :
    MathlibExt.Algebra.Homology.GradedMixedCochainModels.GradedMixed k where
  weight := directSumShiftWeightComplex k
  epsilon := directSumShiftWeightEpsilon k
  closed := directSumShiftWeightEpsilon_closed k
  square := directSumShiftWeightEpsilon_square k

/-- **Canonical readout of a supported original weight term.**

For a supported degree, the actual term $K_w^n$ is canonically isomorphic
to $V$ by forgetting the submodule membership proof; the inverse sends
$x$ to the same vector with its supported membership proof.

Source: derived here. -/
def directSumShiftWeightTermIso (w n : ℤ) (h : directSumShiftWeightSupported w n) :
    directSumShiftWeightTerm k w n ≅ ModuleCat.of k (ℕ →₀ k) where
  hom := ModuleCat.ofHom (directSumShiftWeightSubmodule k w n).subtype
  inv := ModuleCat.ofHom
    { toFun := fun x => ⟨x, (directSumShiftWeight_mem k w n x).2 (Or.inl h)⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro a x; apply Subtype.ext; rfl }
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

/-- **Original lower-term readout at every nonnegative weight.**

For $w\ge0$, the native object in degree $-2w-1$ is the original
coefficient module $V$ via the canonical supported-term isomorphism.

Source: derived here. -/
def directSumShiftWeightLowerIso (w : ℤ) (hw : 0 ≤ w) :
    (directSumShiftWeightComplex k w).X (-2 * w - 1) ≅
      ModuleCat.of k (ℕ →₀ k) :=
  directSumShiftWeightTermIso k w (-2 * w - 1) (Or.inl ⟨hw, rfl⟩)

/-- **Original upper-term readout at every positive weight.**

For $w>0$, the native object in degree $-2w$ is the original
coefficient module $V$ via the same supported-term isomorphism.

Source: derived here. -/
def directSumShiftWeightUpperIso (w : ℤ) (hw : 0 < w) :
    (directSumShiftWeightComplex k w).X (-2 * w) ≅
      ModuleCat.of k (ℕ →₀ k) :=
  directSumShiftWeightTermIso k w (-2 * w) (Or.inr ⟨hw, rfl⟩)

/-- **The missing upper term of weight zero is actually zero.**

The original weight-zero object in degree zero has only the zero vector;
its identity morphism is zero, so it is a native zero object.

Source: derived here. -/
theorem directSumShiftWeightZeroUpper_isZero :
    IsZero ((directSumShiftWeightComplex k 0).X 0) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext x
  apply Subtype.ext
  exact directSumShiftWeightTerm_val_zero k 0 0 (by
    simp [directSumShiftWeightSupported]) x

/-- **Original internal coefficient shift at a positive weight.**

For $w>0$, conjugating the adjacent native differential by the supported
term readouts gives exactly $s:V\to V$. The degree labels are the
original adjacent degrees $-2w-1$ and $(-2w-1)+1$.

Source: derived here. -/
theorem directSumShiftWeightDifferential_readout (w : ℤ) (hw : 0 < w) :
    (directSumShiftWeightLowerIso k w (le_of_lt hw)).inv ≫
        (directSumShiftWeightComplex k w).d (-2 * w - 1) ((-2 * w - 1) + 1) ≫
        (directSumShiftWeightTermIso k w ((-2 * w - 1) + 1)
          (Or.inr ⟨hw, by omega⟩)).hom =
      ModuleCat.ofHom (directSumCoefficientShift k) := by
  rw [directSumShiftWeightComplex_d]
  ext x
  change (if 0 < w ∧ -2 * w - 1 = -2 * w - 1 then
      directSumCoefficientShift k x else 0) = directSumCoefficientShift k x
  simp only [hw, and_self, if_true]

/-- **Original minus-identity mixed coefficient readout.**

For $w\ge0$, the mixed map from the lower term of weight $w$ to the
upper term of weight $w+1$ reads as $-1:V\to V$. This keeps the
actual target degree $(-2w-1)-1$ and its supported-term transport.

Source: derived here. -/
theorem directSumShiftWeightEpsilon_readout (w : ℤ) (hw : 0 ≤ w) :
    (directSumShiftWeightLowerIso k w hw).inv ≫
        (directSumShiftWeightEpsilon k w).v (-2 * w - 1)
          ((-2 * w - 1) - 1) (by omega) ≫
        (directSumShiftWeightTermIso k (w + 1) ((-2 * w - 1) - 1)
          (Or.inr ⟨by omega, by omega⟩)).hom =
      -𝟙 (ModuleCat.of k (ℕ →₀ k)) := by
  rw [directSumShiftWeightEpsilon_v]
  ext x
  change (if 0 ≤ w ∧ -2 * w - 1 = -2 * w - 1 then -x else 0) = -x
  simp only [hw, and_self, if_true]

end CochainComplex.NegativeCyclic
