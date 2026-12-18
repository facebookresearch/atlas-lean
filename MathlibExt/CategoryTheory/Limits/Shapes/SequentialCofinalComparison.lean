/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofinalInverseSchedule
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceFiniteComposition
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceRefinementAgreement
public import Mathlib.CategoryTheory.NatIso

/-!
# Original cofinal inverse comparisons, coefficients and actual limits

Finite refinement agreement proves both return laws for the actual back-map.
The least-above schedule supplies the original cokernel Iso, independently of
upper-schedule choices and naturally in arbitrary coefficients. Native initiality
supplies the actual-limit Iso and its original bonding-map inverse.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

section Cokernels

variable [HasCokernels C]

/-- **The original cofinal back-comparison.**

Here $C$ is preadditive with countable products and cokernels, $A:\mathbb N^{\mathrm{op}}\to C$,
and $L^1(A)=\operatorname{coker}D_A$.
Let $r,s:\mathbb N\to\mathbb N$ be monotone with $n\le r(s(n))$, and let
$A:\mathbb N^{\mathrm{op}}\to C$. On the actual cokernels, the map from
$L^1(r^*A)$ to $L^1(A)$ is $\lambda_s^{r^*A};L^1(\beta)$, where
$\beta:(r\circ s)^*A\to A$ consists of the original bonding maps.

Source: derived here.
-/
def cofinalLimOneBack (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (h : ∀ n, n ≤ r (s n)) (A : ℕᵒᵖ ⥤ C) :
    sequentialLimOne (hr.functor.op ⋙ A) ⟶ sequentialLimOne A :=
  limOneRestriction s hs (hr.functor.op ⋙ A) ≫
    sequentialLimOneMap
      (towerRefinement A id (r ∘ s) monotone_id (hr.comp hs) h)

/-- **The back-comparison returns the original cokernel map.**

Here $C$ is preadditive with countable products and cokernels, $A:\mathbb N^{\mathrm{op}}\to C$,
and $L^1(A)=\operatorname{coker}D_A$.
For $A,r,s,h$ as above,
$\lambda_r^A;\operatorname{back}_{r,s}^A=1_{L^1(A)}$.
The proof uses the actual refinement $\mathrm{id}\le r\circ s$.

Source: derived here.
-/
theorem cofinalLimOneBack_left (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (h : ∀ n, n ≤ r (s n)) (A : ℕᵒᵖ ⥤ C) :
    limOneRestriction r hr A ≫ cofinalLimOneBack r s hr hs h A =
      𝟙 (sequentialLimOne A) := by
  rw [cofinalLimOneBack, ← Category.assoc, limOneRestriction_comp]
  exact (limOneRestriction_refinement A id (r ∘ s)
    monotone_id (hr.comp hs) h).trans (limOneRestriction_id A)

/-- **Original bonding maps factor through a common refinement.**

Here $C$ is preadditive with countable products and cokernels, $A:\mathbb N^{\mathrm{op}}\to C$,
and $L^1(A)=\operatorname{coker}D_A$.
For monotone $r,s,t$ with $n\le r(s(n))$, $s(r(n))\le t(n)$ and
$n\le t(n)$, put $B=r^*A$. Then the actual transformation
$\beta_{t,sr}^B$ followed by $r^*(\beta_{rs,\mathrm{id}}^A)$ is
$\beta_{t,\mathrm{id}}^B$.

Source: derived here.
-/
theorem cofinalBackRefinement_factor (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ r (s n)) (hqt : ∀ n, s (r n) ≤ t n)
    (hit : ∀ n, n ≤ t n) (A : ℕᵒᵖ ⥤ C) :
    towerRefinement (hr.functor.op ⋙ A) (s ∘ r) t (hs.comp hr) ht hqt ≫
        Functor.whiskerLeft hr.functor.op
          (towerRefinement A id (r ∘ s) monotone_id (hr.comp hs) h) =
      towerRefinement (hr.functor.op ⋙ A) id t monotone_id ht hit := by
  ext n : 1
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, towerRefinement_app,
    bonding_subsequence]
  exact bonding_comp A (r n.unop) (r (s (r n.unop))) (r (t n.unop))
    (h (r n.unop)) (hr (hqt n.unop))

/-- **The back-comparison also returns the selected cokernel.**

Here $C$ is preadditive with countable products and cokernels, $A:\mathbb N^{\mathrm{op}}\to C$,
and $L^1(A)=\operatorname{coker}D_A$.
For $A,r,s,h$ as above,
$\operatorname{back}_{r,s}^A;\lambda_r^A=1_{L^1(r^*A)}$.
The common monotone schedule $t(n)=\max(n,s(r(n)))$ proves the return without
assuming $s(r(n))\le n$ or any isomorphism of the original comparison.

Source: derived here.
-/
theorem cofinalLimOneBack_right (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (h : ∀ n, n ≤ r (s n)) (A : ℕᵒᵖ ⥤ C) :
    cofinalLimOneBack r s hr hs h A ≫ limOneRestriction r hr A =
      𝟙 (sequentialLimOne (hr.functor.op ⋙ A)) := by
  let B := hr.functor.op ⋙ A
  let q := s ∘ r
  let t := fun n : ℕ => max n (q n)
  have hq : Monotone q := hs.comp hr
  have ht : Monotone t := by
    intro n m hnm
    exact max_le_max hnm (hq hnm)
  have hqt : ∀ n, q n ≤ t n := fun n => le_max_right _ _
  have hit : ∀ n, n ≤ t n := fun n => le_max_left _ _
  let β := towerRefinement A id (r ∘ s) monotone_id (hr.comp hs) h
  let βqt := towerRefinement B q t hq ht hqt
  let βit := towerRefinement B id t monotone_id ht hit
  have hfactor : βqt ≫ Functor.whiskerLeft hr.functor.op β = βit :=
    cofinalBackRefinement_factor r s t hr hs ht h hqt hit A
  change (limOneRestriction s hs B ≫ sequentialLimOneMap β) ≫
    limOneRestriction r hr A = 𝟙 (sequentialLimOne B)
  calc
    (limOneRestriction s hs B ≫ sequentialLimOneMap β) ≫
        limOneRestriction r hr A =
        limOneRestriction s hs B ≫
          (sequentialLimOneMap β ≫ limOneRestriction r hr A) :=
      Category.assoc _ _ _
    _ = limOneRestriction s hs B ≫
        (limOneRestriction r hr ((hr.comp hs).functor.op ⋙ A) ≫
          sequentialLimOneMap (Functor.whiskerLeft hr.functor.op β)) := by
      rw [limOneRestriction_naturality]
    _ = limOneRestriction q hq B ≫
        sequentialLimOneMap (Functor.whiskerLeft hr.functor.op β) := by
      rw [← Category.assoc, limOneRestriction_comp]
    _ = (limOneRestriction t ht B ≫ sequentialLimOneMap βqt) ≫
        sequentialLimOneMap (Functor.whiskerLeft hr.functor.op β) := by
      rw [limOneRestriction_refinement]
    _ = limOneRestriction t ht B ≫
        sequentialLimOneMap (βqt ≫ Functor.whiskerLeft hr.functor.op β) := by
      rw [sequentialLimOneMap_comp, Category.assoc]
    _ = limOneRestriction t ht B ≫ sequentialLimOneMap βit := by rw [hfactor]
    _ = limOneRestriction id monotone_id B :=
      limOneRestriction_refinement B id t monotone_id ht hit
    _ = 𝟙 (sequentialLimOne B) := limOneRestriction_id B

/-- **Actual cofinal isomorphism of the original Roos cokernels.**

Here $C$ is preadditive with countable products and cokernels, $A:\mathbb N^{\mathrm{op}}\to C$,
and $L^1(A)=\operatorname{coker}D_A$.
For monotone cofinal $r$ and $A$, the Iso
$L^1(A)\cong L^1(r^*A)$ has forward map $\lambda_r^A$ and inverse the
back-comparison along the actual least-above schedule $\nu$.
Both inverse laws are proved from finite refinement maps.

Source: derived here.
-/
def cofinalLimOneIso (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) (A : ℕᵒᵖ ⥤ C) :
    sequentialLimOne A ≅ sequentialLimOne (hr.functor.op ⋙ A) where
  hom := limOneRestriction r hr A
  inv := cofinalLimOneBack r (leastCofinalIndex r hc) hr
    (leastCofinalIndex_monotone r hc) (leastCofinalIndex_spec r hc) A
  hom_inv_id := cofinalLimOneBack_left r (leastCofinalIndex r hc) hr
    (leastCofinalIndex_monotone r hc) (leastCofinalIndex_spec r hc) A
  inv_hom_id := cofinalLimOneBack_right r (leastCofinalIndex r hc) hr
    (leastCofinalIndex_monotone r hc) (leastCofinalIndex_spec r hc) A

/-- **The cofinal Iso retains the original forward map.**

Here $C$ is preadditive with countable products and cokernels, $A:\mathbb N^{\mathrm{op}}\to C$,
and $L^1(A)=\operatorname{coker}D_A$.
For $A,r,h_r,h_c$, its forward morphism is exactly $\lambda_r^A$.

Source: derived here.
-/
theorem cofinalLimOneIso_hom (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) (A : ℕᵒᵖ ⥤ C) :
    (cofinalLimOneIso r hr hc A).hom = limOneRestriction r hr A := rfl

/-- **Any actual upper inverse schedule gives the same inverse.**

Here $C$ is preadditive with countable products and cokernels, $A:\mathbb N^{\mathrm{op}}\to C$,
and $L^1(A)=\operatorname{coker}D_A$.
For monotone cofinal $r$, monotone $s$ satisfying $n\le r(s(n))$, and $A$,
$\operatorname{back}_{r,s}^A=(\operatorname{cofinalIso}_r^A)^{-1}$.
The index bound is the only additional premise.

Source: derived here.
-/
theorem cofinalLimOneBack_eq_inv (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ r k) (h : ∀ n, n ≤ r (s n)) (A : ℕᵒᵖ ⥤ C) :
    cofinalLimOneBack r s hr hs h A = (cofinalLimOneIso r hr hc A).inv := by
  let e := cofinalLimOneIso r hr hc A
  calc
    cofinalLimOneBack r s hr hs h A =
        (e.inv ≫ e.hom) ≫ cofinalLimOneBack r s hr hs h A := by
      rw [e.inv_hom_id, Category.id_comp]
    _ = e.inv ≫ (e.hom ≫ cofinalLimOneBack r s hr hs h A) :=
      Category.assoc _ _ _
    _ = e.inv := by
      rw [show e.hom ≫ cofinalLimOneBack r s hr hs h A = 𝟙 _ from
        cofinalLimOneBack_left r s hr hs h A, Category.comp_id]

/-- **Choice independence for two actual upper schedules.**

Here $C$ is preadditive with countable products and cokernels, $A:\mathbb N^{\mathrm{op}}\to C$,
and $L^1(A)=\operatorname{coker}D_A$.
For monotone cofinal $r$ and monotone $s_1,s_2$ with
$n\le r(s_i(n))$, the two explicit back-comparisons on $L^1(r^*A)$ agree.

Source: derived here.
-/
theorem cofinalLimOneBack_choice (r s₁ s₂ : ℕ → ℕ)
    (hr : Monotone r) (hs₁ : Monotone s₁) (hs₂ : Monotone s₂)
    (hc : ∀ n, ∃ k, n ≤ r k) (h₁ : ∀ n, n ≤ r (s₁ n))
    (h₂ : ∀ n, n ≤ r (s₂ n)) (A : ℕᵒᵖ ⥤ C) :
    cofinalLimOneBack r s₁ hr hs₁ h₁ A = cofinalLimOneBack r s₂ hr hs₂ h₂ A := by
  rw [cofinalLimOneBack_eq_inv r s₁ hr hs₁ hc h₁,
    cofinalLimOneBack_eq_inv r s₂ hr hs₂ hc h₂]

/-- **Original projection characteristic of the cofinal forward Iso.**

Here $C$ is preadditive with countable products and cokernels, $A:\mathbb N^{\mathrm{op}}\to C$,
and $L^1(A)=\operatorname{coker}D_A$.
For $A,r,h_r,h_c$, the original cokernel projection satisfies
$\pi_A;\operatorname{cofinalIso}_r^A=Q_r^A;\pi_{r^*A}$.

Source: derived here.
-/
@[reassoc]
theorem cofinalLimOneIso_projection (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) (A : ℕᵒᵖ ⥤ C) :
    sequentialLimOneπ A ≫ (cofinalLimOneIso r hr hc A).hom =
      defectRestriction r hr A ≫ sequentialLimOneπ (hr.functor.op ⋙ A) :=
  limOneRestriction_projection r hr A

/-- **Original projection characteristic of every back-comparison.**

Here $C$ is preadditive with countable products and cokernels, $A:\mathbb N^{\mathrm{op}}\to C$,
and $L^1(A)=\operatorname{coker}D_A$.
For $A,r,s,h$, the inverse readout is the original finite map $Q_s^{r^*A}$
followed by the product map of the original bonding transformation and $\pi_A$.

Source: derived here.
-/
@[reassoc]
theorem cofinalLimOneBack_projection (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (h : ∀ n, n ≤ r (s n)) (A : ℕᵒᵖ ⥤ C) :
    sequentialLimOneπ (hr.functor.op ⋙ A) ≫ cofinalLimOneBack r s hr hs h A =
      defectRestriction s hs (hr.functor.op ⋙ A) ≫
        sequentialProductMap
          (towerRefinement A id (r ∘ s) monotone_id (hr.comp hs) h) ≫
        sequentialLimOneπ A := by
  rw [cofinalLimOneBack, ← Category.assoc, limOneRestriction_projection,
    Category.assoc, sequentialLimOneπ_comp_map]


/-- **Arbitrary coefficients commute with the original cofinal forward map.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ denote inverse sequences
in $C$, and $L^1(A)=\operatorname{coker}D_A$.
For a tower morphism $\alpha:A\to B$ and monotone cofinal $r$,
$L^1(\alpha);e_B=e_A;L^1(r^*\alpha)$, where $e_A$ is the actual
cofinal cokernel Iso. No coefficient invertibility or exactness is assumed.

Source: derived here.
-/
@[reassoc]
theorem cofinalLimOneIso_hom_naturality (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialLimOneMap α ≫ (cofinalLimOneIso r hr hc B).hom =
      (cofinalLimOneIso r hr hc A).hom ≫
        sequentialLimOneMap (Functor.whiskerLeft hr.functor.op α) :=
  limOneRestriction_naturality r hr α

/-- **Arbitrary coefficients commute with the proved cofinal inverse.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ denote inverse sequences
in $C$, and $L^1(A)=\operatorname{coker}D_A$.
For $A,B,\alpha,r,h_r,h_c$ as above,
$L^1(r^*\alpha);e_B^{-1}=e_A^{-1};L^1(\alpha)$.
This is a consequence of the original forward square and both earned inverse laws.

Source: derived here.
-/
@[reassoc]
theorem cofinalLimOneIso_inv_naturality (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialLimOneMap (Functor.whiskerLeft hr.functor.op α) ≫
        (cofinalLimOneIso r hr hc B).inv =
      (cofinalLimOneIso r hr hc A).inv ≫ sequentialLimOneMap α := by
  let eA := cofinalLimOneIso r hr hc A
  let eB := cofinalLimOneIso r hr hc B
  apply (cancel_mono eB.hom).1
  calc
    (sequentialLimOneMap (Functor.whiskerLeft hr.functor.op α) ≫ eB.inv) ≫
        eB.hom = sequentialLimOneMap (Functor.whiskerLeft hr.functor.op α) := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (eA.inv ≫ sequentialLimOneMap α) ≫ eB.hom := by
      symm
      calc
        (eA.inv ≫ sequentialLimOneMap α) ≫ eB.hom =
            eA.inv ≫ (sequentialLimOneMap α ≫ eB.hom) := Category.assoc _ _ _
        _ = eA.inv ≫
            (eA.hom ≫ sequentialLimOneMap (Functor.whiskerLeft hr.functor.op α)) := by
          rw [cofinalLimOneIso_hom_naturality]
        _ = sequentialLimOneMap (Functor.whiskerLeft hr.functor.op α) := by
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **Every actual upper back-schedule is natural in arbitrary coefficients.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ denote inverse sequences
in $C$, and $L^1(A)=\operatorname{coker}D_A$.
For monotone $r,s$ with $n\le r(s(n))$, cofinal $r$, and $\alpha:A\to B$,
$L^1(r^*\alpha);\operatorname{back}_{r,s}^B
=\operatorname{back}_{r,s}^A;L^1(\alpha)$.

Source: derived here.
-/
@[reassoc]
theorem cofinalLimOneBack_naturality (r s : ℕ → ℕ) (hr : Monotone r)
    (hs : Monotone s) (hc : ∀ n, ∃ k, n ≤ r k)
    (h : ∀ n, n ≤ r (s n)) {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialLimOneMap (Functor.whiskerLeft hr.functor.op α) ≫
        cofinalLimOneBack r s hr hs h B =
      cofinalLimOneBack r s hr hs h A ≫ sequentialLimOneMap α := by
  rw [cofinalLimOneBack_eq_inv r s hr hs hc h,
    cofinalLimOneBack_eq_inv r s hr hs hc h]
  exact cofinalLimOneIso_inv_naturality r hr hc α

/-- **The cofinal family is a NatIso of the existing original cokernel functors.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ denote inverse sequences
in $C$, and $L^1(A)=\operatorname{coker}D_A$.
For monotone cofinal $r$, the actual Isos form
$L^1\cong L^1\circ r^*$ on the category of inverse sequences in $C$.
The functor $r^*$ is the native left-whiskering functor.

Source: derived here.
-/
def cofinalLimOneNatIso (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) :
    sequentialLimOneFunctor (C := C) ≅
      (Functor.whiskeringLeft ℕᵒᵖ ℕᵒᵖ C).obj hr.functor.op ⋙
        sequentialLimOneFunctor (C := C) :=
  NatIso.ofComponents (cofinalLimOneIso r hr hc) fun α =>
    cofinalLimOneIso_hom_naturality r hr hc α

/-- **The natural family has the original forward components.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ denote inverse sequences
in $C$, and $L^1(A)=\operatorname{coker}D_A$.
For $A$ and monotone cofinal $r$,
$(\operatorname{cofinalNatIso}_r).\mathrm{hom}_A=\lambda_r^A$.

Source: derived here.
-/
theorem cofinalLimOneNatIso_hom_app (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) (A : ℕᵒᵖ ⥤ C) :
    (cofinalLimOneNatIso (C := C) r hr hc).hom.app A =
      limOneRestriction r hr A := rfl

/-- **The natural inverse has every admissible original back-readout.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ denote inverse sequences
in $C$, and $L^1(A)=\operatorname{coker}D_A$.
For monotone cofinal $r$, monotone $s$ with $n\le r(s(n))$, and $A$,
the inverse component of the actual NatIso is $\operatorname{back}_{r,s}^A$.

Source: derived here.
-/
theorem cofinalLimOneNatIso_inv_app (r s : ℕ → ℕ) (hr : Monotone r)
    (hs : Monotone s) (hc : ∀ n, ∃ k, n ≤ r k)
    (h : ∀ n, n ≤ r (s n)) (A : ℕᵒᵖ ⥤ C) :
    (cofinalLimOneNatIso (C := C) r hr hc).inv.app A =
      cofinalLimOneBack r s hr hs h A :=
  (cofinalLimOneBack_eq_inv r s hr hs hc h A).symm

/-- **Coefficient compositions retain the actual inverse square.**

Here $C$ is preadditive with countable products and cokernels; $A,B,D$ denote inverse sequences
in $C$, and $L^1(A)=\operatorname{coker}D_A$.
For composable tower morphisms $\alpha:A\to B$, $\gamma:B\to D$ and monotone
cofinal $r$, the component of the composite coefficient satisfies
$L^1(r^*(\alpha\gamma));e_D^{-1}=e_A^{-1};L^1(\alpha\gamma)$.

Source: derived here.
-/
theorem cofinalLimOneIso_inv_naturality_comp (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) {A B D : ℕᵒᵖ ⥤ C}
    (α : A ⟶ B) (γ : B ⟶ D) :
    sequentialLimOneMap (Functor.whiskerLeft hr.functor.op (α ≫ γ)) ≫
        (cofinalLimOneIso r hr hc D).inv =
      (cofinalLimOneIso r hr hc A).inv ≫ sequentialLimOneMap (α ≫ γ) :=
  cofinalLimOneIso_inv_naturality r hr hc (α ≫ γ)

/-- **The original refinement map is the canonical cofinal comparison.**
Let $C$ be preadditive with countable products and cokernels, let
$A:\mathbb N^{\mathrm{op}}\to C$, and let $r\le s$ be monotone cofinal
schedules. Their original transformation $\beta:s^*A\to r^*A$ satisfies
$e_s^{-1};e_r=L^1(\beta)$ on the actual Roos cokernels.

Source: derived here.
-/
theorem cofinalLimOneIso_refinement (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k)
    (h : ∀ n, r n ≤ s n) (A : ℕᵒᵖ ⥤ C) :
    (cofinalLimOneIso s hs hcs A).inv ≫ (cofinalLimOneIso r hr hcr A).hom =
      sequentialLimOneMap (towerRefinement A r s hr hs h) := by
  let eS := cofinalLimOneIso s hs hcs A
  let eR := cofinalLimOneIso r hr hcr A
  have hcomm : eS.hom ≫ sequentialLimOneMap (towerRefinement A r s hr hs h) =
      eR.hom := limOneRestriction_refinement A r s hr hs h
  calc
    eS.inv ≫ eR.hom =
        eS.inv ≫ (eS.hom ≫ sequentialLimOneMap (towerRefinement A r s hr hs h)) :=
      congrArg (fun f => eS.inv ≫ f) hcomm.symm
    _ = sequentialLimOneMap (towerRefinement A r s hr hs h) := by
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **Cofinal refinement earns an Iso on the actual cokernels.**
For $C,A,r,s$ as above, the actual induced morphism
$L^1(\beta):L^1(s^*A)\to L^1(r^*A)$ is an isomorphism.
The original coefficient components are not required to be invertible or epimorphic.

Source: derived here.
-/
theorem cofinalLimOne_refinement_isIso (r s : ℕ → ℕ) (hr : Monotone r)
    (hs : Monotone s) (hcr : ∀ n, ∃ k, n ≤ r k) (hcs : ∀ n, ∃ k, n ≤ s k)
    (h : ∀ n, r n ≤ s n) (A : ℕᵒᵖ ⥤ C) :
    IsIso (sequentialLimOneMap (towerRefinement A r s hr hs h)) := by
  let e := (cofinalLimOneIso s hs hcs A).symm.trans (cofinalLimOneIso r hr hcr A)
  have he : e.hom = sequentialLimOneMap (towerRefinement A r s hr hs h) :=
    cofinalLimOneIso_refinement r s hr hs hcr hcs h A
  rw [← he]
  infer_instance


end Cokernels

omit [Preadditive C] [HasCountableProducts C] in
/-- **Cofinality transfers existence of the original limit.**
For an arbitrary category $C$, monotone cofinal $r$ and inverse sequence
$A:\mathbb N^{\mathrm{op}}\to C$ with a limit, the earned native initiality
of $r^{\mathrm{op}}$ supplies a limit of $r^*A$.

Source: derived here.
-/
theorem hasLimit_cofinal (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) (A : ℕᵒᵖ ⥤ C) [HasLimit A] :
    HasLimit (hr.functor.op ⋙ A) := by
  letI : hr.functor.op.Initial := cofinalIndex_initial r hr hc
  infer_instance

omit [Preadditive C] [HasCountableProducts C] in
/-- **The native actual-limit Iso of the intrinsic cofinal schedule.**
For any category $C$, monotone cofinal $r$ and the actual limits of
$A,r^*A$, the native initial-limit Iso gives $\lim A\cong\lim r^*A$.
Its forward morphism is the original restriction; products and exactness
are not needed for this limit comparison.

Source: derived here.
-/
def cofinalLimitIso (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (hr.functor.op ⋙ A)] :
    limit A ≅ limit (hr.functor.op ⋙ A) := by
  letI : hr.functor.op.Initial := cofinalIndex_initial r hr hc
  exact (Functor.Initial.limitIso hr.functor.op A).symm

omit [Preadditive C] [HasCountableProducts C] in
/-- **Original forward-map characteristic on the chosen limits.**
For $C,A,r,h_r,h_c$ with the actual limits above,
$e_A=\operatorname{pre}_{r^{\mathrm{op}}}^A$.

Source: derived here.
-/
theorem cofinalLimitIso_hom (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (hr.functor.op ⋙ A)] :
    (cofinalLimitIso r hr hc A).hom = limit.pre A hr.functor.op := rfl

omit [Preadditive C] [HasCountableProducts C] in
/-- **The actual upper-schedule inverse on limits.**
For a category $C$, monotone $r,s$ with $n\le r(s(n))$, and the actual
limits of $A,r^*A,(r\circ s)^*A$, the back-map is
$\operatorname{pre}_s^{r^*A};\lim(\beta)$.
Here $\beta:(r\circ s)^*A\to A$ is obtained by the native right-whiskering
of the original index refinement by $A$.

Source: derived here.
-/
def cofinalLimitBack (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (h : ∀ n, n ≤ r (s n)) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit ((hr.comp hs).functor.op ⋙ A)] :
    limit (hr.functor.op ⋙ A) ⟶ limit A :=
  limit.pre (hr.functor.op ⋙ A) hs.functor.op ≫
    limMap (Functor.whiskerRight (indexRefinement id (r ∘ s)
      monotone_id (hr.comp hs) h) A)

omit [Preadditive C] [HasCountableProducts C] in
/-- **The original cone legs prove the limit return.**
For $C,A,r,s,h$ with the actual limits above,
$\operatorname{pre}_r^A;\operatorname{back}_{r,s}^A=1_{\lim A}$.
Each component is the native cone equation at $n\le r(s(n))$.

Source: derived here.
-/
theorem cofinalLimitBack_left (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (h : ∀ n, n ≤ r (s n)) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit ((hr.comp hs).functor.op ⋙ A)] :
    limit.pre A hr.functor.op ≫ cofinalLimitBack r s hr hs h A = 𝟙 (limit A) := by
  apply limit.hom_ext
  intro n
  simp only [cofinalLimitBack, Category.assoc, limMap_π, limit.pre_π,
    Functor.whiskerRight_app, Category.id_comp]
  change limit.π A (op (r (s n.unop))) ≫
    A.map (homOfLE (h n.unop)).op = limit.π A n
  exact limit.w A (homOfLE (h n.unop)).op

omit [Preadditive C] [HasCountableProducts C] in
/-- **Every actual upper schedule reads the native cofinal inverse.**
For a category $C$, monotone cofinal $r$, monotone $s$ with
$n\le r(s(n))$, and the actual limits, the constructed back-map is $e_A^{-1}$.

Source: derived here.
-/
theorem cofinalLimitBack_eq_inv (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ r k) (h : ∀ n, n ≤ r (s n)) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit ((hr.comp hs).functor.op ⋙ A)] :
    cofinalLimitBack r s hr hs h A = (cofinalLimitIso r hr hc A).inv := by
  let e := cofinalLimitIso r hr hc A
  calc
    cofinalLimitBack r s hr hs h A =
        (e.inv ≫ e.hom) ≫ cofinalLimitBack r s hr hs h A := by
      rw [e.inv_hom_id, Category.id_comp]
    _ = e.inv ≫ (e.hom ≫ cofinalLimitBack r s hr hs h A) := Category.assoc _ _ _
    _ = e.inv := by
      rw [show e.hom ≫ cofinalLimitBack r s hr hs h A = 𝟙 _ from
        cofinalLimitBack_left r s hr hs h A, Category.comp_id]

omit [Preadditive C] [HasCountableProducts C] in
/-- **Actual limit inverse maps are independent of the upper schedule.**
For a category $C$, monotone cofinal $r$, two monotone upper schedules
$s_1,s_2$ and the corresponding actual limits, their back-maps agree.

Source: derived here.
-/
theorem cofinalLimitBack_choice (r s₁ s₂ : ℕ → ℕ)
    (hr : Monotone r) (hs₁ : Monotone s₁) (hs₂ : Monotone s₂)
    (hc : ∀ n, ∃ k, n ≤ r k) (h₁ : ∀ n, n ≤ r (s₁ n))
    (h₂ : ∀ n, n ≤ r (s₂ n)) (A : ℕᵒᵖ ⥤ C)
    [HasLimit A] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit ((hr.comp hs₁).functor.op ⋙ A)]
    [HasLimit ((hr.comp hs₂).functor.op ⋙ A)] :
    cofinalLimitBack r s₁ hr hs₁ h₁ A = cofinalLimitBack r s₂ hr hs₂ h₂ A := by
  rw [cofinalLimitBack_eq_inv r s₁ hr hs₁ hc h₁,
    cofinalLimitBack_eq_inv r s₂ hr hs₂ hc h₂]

omit [Preadditive C] [HasCountableProducts C] in
/-- **Original cofinal limit restrictions commute with arbitrary coefficients.**
For a category $C$, $\alpha:A\to B$, monotone cofinal $r$ and the actual
limits, $\lim(\alpha);e_B=e_A;\lim(r^*\alpha)$ by the original cone legs.

Source: derived here.
-/
theorem cofinalLimitIso_hom_naturality (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B)
    [HasLimit A] [HasLimit B] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit (hr.functor.op ⋙ B)] :
    limMap α ≫ (cofinalLimitIso r hr hc B).hom =
      (cofinalLimitIso r hr hc A).hom ≫ limMap (Functor.whiskerLeft hr.functor.op α) := by
  rw [cofinalLimitIso_hom, cofinalLimitIso_hom]
  apply limit.hom_ext
  intro n
  calc
    (limMap α ≫ limit.pre B hr.functor.op) ≫
        limit.π (hr.functor.op ⋙ B) n =
        limMap α ≫ (limit.pre B hr.functor.op ≫ limit.π (hr.functor.op ⋙ B) n) :=
      Category.assoc _ _ _
    _ = limMap α ≫ limit.π B (hr.functor.op.obj n) := by rw [limit.pre_π]
    _ = limit.π A (hr.functor.op.obj n) ≫ α.app (hr.functor.op.obj n) :=
      limMap_π α (hr.functor.op.obj n)
    _ = (limit.pre A hr.functor.op ≫ limit.π (hr.functor.op ⋙ A) n) ≫
        α.app (hr.functor.op.obj n) := by rw [limit.pre_π]
    _ = limit.pre A hr.functor.op ≫
        (limit.π (hr.functor.op ⋙ A) n ≫ α.app (hr.functor.op.obj n)) :=
      Category.assoc _ _ _
    _ = limit.pre A hr.functor.op ≫
        (limMap (Functor.whiskerLeft hr.functor.op α) ≫
          limit.π (hr.functor.op ⋙ B) n) := by
      rw [limMap_π, Functor.whiskerLeft_app]
    _ = (limit.pre A hr.functor.op ≫ limMap (Functor.whiskerLeft hr.functor.op α)) ≫
        limit.π (hr.functor.op ⋙ B) n := (Category.assoc _ _ _).symm

omit [Preadditive C] [HasCountableProducts C] in
/-- **Native cofinal limit inverses commute with arbitrary coefficients.**
For a category $C$, $\alpha:A\to B$, monotone cofinal $r$ and the actual
limits, $\lim(r^*\alpha);e_B^{-1}=e_A^{-1};\lim(\alpha)$ follows from the
original forward square and the earned native inverse laws.

Source: derived here.
-/
theorem cofinalLimitIso_inv_naturality (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B)
    [HasLimit A] [HasLimit B] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit (hr.functor.op ⋙ B)] :
    limMap (Functor.whiskerLeft hr.functor.op α) ≫ (cofinalLimitIso r hr hc B).inv =
      (cofinalLimitIso r hr hc A).inv ≫ limMap α := by
  let eA := cofinalLimitIso r hr hc A
  let eB := cofinalLimitIso r hr hc B
  apply (cancel_mono eB.hom).1
  calc
    (limMap (Functor.whiskerLeft hr.functor.op α) ≫ eB.inv) ≫ eB.hom =
        limMap (Functor.whiskerLeft hr.functor.op α) := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (eA.inv ≫ limMap α) ≫ eB.hom := by
      symm
      calc
        (eA.inv ≫ limMap α) ≫ eB.hom = eA.inv ≫ (limMap α ≫ eB.hom) :=
          Category.assoc _ _ _
        _ = eA.inv ≫ (eA.hom ≫ limMap (Functor.whiskerLeft hr.functor.op α)) := by
          rw [cofinalLimitIso_hom_naturality]
        _ = limMap (Functor.whiskerLeft hr.functor.op α) := by
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end CategoryTheory.Limits.SequentialSubsequence
