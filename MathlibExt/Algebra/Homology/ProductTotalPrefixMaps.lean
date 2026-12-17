/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailNaturality
public import MathlibExt.Algebra.Homology.Homotopy.GradedKernelQuotient
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Finite-prefix quotients and maps of product totals

Let \(D\) be abelian, and let \(K\) be an integer chain bicomplex in \(D^{\mathrm{op}}\) with an existing total.
Write \(T(K)=(K.\mathrm{total})^{\mathrm{unop}}\). The projection
\(\pi_{p,n}:T(K)_n\to\prod_{r<p}((K_{n-r})_r)^{\mathrm{unop}}\) records the first \(p\) nonnegative resolution
coordinates. If the negative resolution cells of \(K\) vanish, its differential preserves these kernels. Their
cokernels form the finite-prefix complexes \(P_p(K)\).

The coordinate identities characterize the projections. Nested kernels give transitions \(P_q(K)\to P_p(K)\) for
\(p\le q\). A bicomplex map \(K\to L\) induces maps \(P_p(L)\to P_p(K)\) and a transformation of the inverse
towers, compatible with every cutoff, identity and composition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂.ProductTotalPrefix

variable {D : Type u} [Category.{v} D] [Abelian D]

abbrev cell (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) (n : ℤ) (r : ℕ) : D :=
  Opposite.unop ((K.X (n - (r : ℤ))).X (r : ℤ))

abbrev terms (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) (p : ℕ) (n : ℤ) : D :=
  ∏ᶜ (fun r : Fin p => cell K n (r : ℕ))

variable (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

/--
The projection \(T(K)_n\to\prod_{r<p}((K_{n-r})_r)^{\mathrm{unop}}\) records the first \(p\) nonnegative resolution
coordinates.
-/
def projection (p : ℕ) (n : ℤ) : K.oppositeTotalComplex.X n ⟶ terms K p n :=
  Pi.lift (fun r : Fin p => K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega))

@[reassoc]
theorem projection_π (p : ℕ) (n : ℤ) (r : Fin p) :
    projection K p n ≫ Pi.π (fun s : Fin p => cell K n (s : ℕ)) r =
      K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) :=
  Pi.lift_π _ _

/--
The resolution tail cut at \(a\) has zero cells in each resolution degree \(r<a\).
-/
theorem resolutionTail_vanishes_below (a q r : ℤ) (hr : r < a) :
    IsZero (((K.resolutionTail a).X q).X r) :=
  (K.X q).isZero_stupidTrunc_X (HomologicalComplex.resolutionTailEmbedding a) r (by
    intro m hm
    change a + (m : ℤ) = r at hm
    omega)

section ChosenProjection

variable (π : ∀ p n, K.oppositeTotalComplex.X n ⟶ terms K p n)
  (hπ : ∀ p n (r : Fin p), π p n ≫ Pi.π (fun s : Fin p => cell K n (s : ℕ)) r =
    K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega))
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))

include hπ in
/--
The diagonal-coordinate identities uniquely determine a projection \(\pi_{p,n}\), which therefore equals the
product-coordinate projection.
-/
theorem chosenProjection_eq (p : ℕ) (n : ℤ) : π p n = projection K p n := by
  apply Pi.hom_ext
  intro r
  rw [hπ, projection_π]

include hπ in
private theorem kernel_coordinate (p : ℕ) (n q : ℤ) (r : ℕ) (hr : r < p)
    (h : q + (r : ℤ) = n) :
    kernel.ι (π p n) ≫ K.oppositeTotalProjection q (r : ℤ) n h = 0 := by
  have hq : q = n - (r : ℤ) := by omega
  subst q
  rw [← hπ p n ⟨r, hr⟩, ← Category.assoc, kernel.condition, zero_comp]

include hz in
private theorem projection_negative (q r n : ℤ) (hr : r < 0) (h : q + r = n) :
    K.oppositeTotalProjection q r n h = 0 := by
  have hi : K.ιTotal (.down ℤ) q r n h = 0 := (hz q r hr).eq_of_src _ _
  simpa only [oppositeTotalProjection, unop_zero] using congrArg Quiver.Hom.unop hi

include hπ hz in
/--
The differential of \(T(K)\) maps \(\ker\pi_{p,i}\) into \(\ker\pi_{p,j}\), so the degreewise kernels form a
complex.
-/
theorem kernel_d (p : ℕ) (i j : ℤ) :
    (kernel.ι (π p i) ≫ K.oppositeTotalComplex.d i j) ≫ π p j = 0 := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · change i + 1 = j at hij
    subst j
    apply Pi.hom_ext
    intro r
    rw [Category.assoc, hπ, zero_comp, Category.assoc,
      K.oppositeTotal_d_projection (i + 1 - (r : ℤ)) (r : ℤ) i (by omega),
      Preadditive.comp_add, Linear.comp_units_smul]
    have hh : kernel.ι (π p i) ≫
        (K.oppositeTotalProjection ((i + 1 - (r : ℤ)) - 1) (r : ℤ) i (by omega) ≫
          ((K.d (i + 1 - (r : ℤ)) ((i + 1 - (r : ℤ)) - 1)).f (r : ℤ)).unop) = 0 := by
      rw [← Category.assoc, kernel_coordinate K π hπ p i _ (r : ℕ) r.isLt (by omega), zero_comp]
    rw [hh, zero_add]
    have hv : kernel.ι (π p i) ≫
        (K.oppositeTotalProjection (i + 1 - (r : ℤ)) ((r : ℤ) - 1) i (by omega) ≫
          ((K.X (i + 1 - (r : ℤ))).d (r : ℤ) ((r : ℤ) - 1)).unop) = 0 := by
      rcases r with ⟨r, hr⟩
      cases r with
      | zero =>
        rw [projection_negative K hz _ _ _ (by simp) (by omega), zero_comp, comp_zero]
      | succ r =>
        have hc : (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) := by omega
        rw [hc, ← Category.assoc, kernel_coordinate K π hπ p i _ r (by omega) (by omega), zero_comp]
    rw [hv, smul_zero]
  · rw [K.oppositeTotalComplex.shape i j hij, comp_zero, zero_comp]

/--
The degreewise kernels of \(\pi_{p,n}\), with their induced differentials, form a cochain complex.
-/
def kernelComplex (p : ℕ) : CochainComplex D ℤ :=
  gradedKernelComplex K.oppositeTotalComplex (terms K p) (π p) (kernel_d K π hπ hz p)

def kernelInclusion (p : ℕ) : kernelComplex K π hπ hz p ⟶ K.oppositeTotalComplex :=
  gradedKernelInclusion K.oppositeTotalComplex (terms K p) (π p) (kernel_d K π hπ hz p)

/--
The prefix \(P_p(K)\) is the cokernel of the differential-stable kernel inclusion into \(T(K)\).
-/
def quotientComplex (p : ℕ) : CochainComplex D ℤ :=
  gradedKernelQuotient K.oppositeTotalComplex (terms K p) (π p) (kernel_d K π hπ hz p)

def quotientProjection (p : ℕ) : K.oppositeTotalComplex ⟶ quotientComplex K π hπ hz p :=
  gradedKernelQuotientProjection K.oppositeTotalComplex (terms K p) (π p) (kernel_d K π hπ hz p)

instance quotientProjection_epi (p : ℕ) : Epi (quotientProjection K π hπ hz p) := by
  dsimp only [quotientProjection, gradedKernelQuotientProjection]
  infer_instance

include hπ in
private theorem kernel_nested {p q : ℕ} (hpq : p ≤ q) (n : ℤ) :
    (kernel.ι (π q n) ≫ (𝟙 K.oppositeTotalComplex).f n) ≫ π p n = 0 := by
  rw [HomologicalComplex.id_f, Category.comp_id]
  apply Pi.hom_ext
  intro r
  rw [Category.assoc, hπ, zero_comp]
  exact kernel_coordinate K π hπ q n _ (r : ℕ) (lt_of_lt_of_le r.isLt hpq) (by omega)

/--
For \(p\le q\), inclusion of the nested kernels induces the quotient transition \(P_q(K)\to P_p(K)\).
-/
def transition {p q : ℕ} (hpq : p ≤ q) :
    quotientComplex K π hπ hz q ⟶ quotientComplex K π hπ hz p :=
  gradedKernelQuotientMap K.oppositeTotalComplex (terms K q) (π q) (kernel_d K π hπ hz q)
    (terms K p) (π p) (kernel_d K π hπ hz p) (𝟙 K.oppositeTotalComplex)
    (by exact kernel_nested K π hπ hpq)

@[reassoc]
theorem transition_projection {p q : ℕ} (hpq : p ≤ q) :
    quotientProjection K π hπ hz q ≫ transition K π hπ hz hpq = quotientProjection K π hπ hz p := by
  simpa only [Category.id_comp] using gradedKernelQuotientMap_projection
    K.oppositeTotalComplex (terms K q) (π q) (kernel_d K π hπ hz q)
    (terms K p) (π p) (kernel_d K π hπ hz p) (𝟙 K.oppositeTotalComplex)
    (kernel_nested K π hπ hpq)

@[simp]
theorem transition_id (p : ℕ) : transition K π hπ hz (le_refl p) = 𝟙 _ := by
  apply (cancel_epi (quotientProjection K π hπ hz p)).1
  rw [transition_projection, Category.comp_id]

theorem transition_comp {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    transition K π hπ hz hqr ≫ transition K π hπ hz hpq = transition K π hπ hz (hpq.trans hqr) := by
  apply (cancel_epi (quotientProjection K π hπ hz r)).1
  rw [← Category.assoc, transition_projection, transition_projection, transition_projection]

/--
The prefix complexes and their cutoff transitions define an inverse tower indexed by \(\mathbb N^{\mathrm{op}}\).
-/
def tower : ℕᵒᵖ ⥤ CochainComplex D ℤ where
  obj p := quotientComplex K π hπ hz p.unop
  map f := transition K π hπ hz (leOfHom f.unop)
  map_id p := transition_id K π hπ hz p.unop
  map_comp f g := (transition_comp K π hπ hz (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp]
theorem tower_map {p q : ℕ} (hpq : p ≤ q) :
    (tower K π hπ hz).map (homOfLE hpq).op = transition K π hπ hz hpq := rfl

end ChosenProjection

section Maps

variable {K L M : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)] [M.HasTotal (.down ℤ)]
  (πK : ∀ p n, K.oppositeTotalComplex.X n ⟶ terms K p n)
  (hK : ∀ p n (r : Fin p), πK p n ≫ Pi.π (fun s : Fin p => cell K n (s : ℕ)) r =
    K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega))
  (zK : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
  (πL : ∀ p n, L.oppositeTotalComplex.X n ⟶ terms L p n)
  (hL : ∀ p n (r : Fin p), πL p n ≫ Pi.π (fun s : Fin p => cell L n (s : ℕ)) r =
    L.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega))
  (zL : ∀ q r : ℤ, r < 0 → IsZero ((L.X q).X r))

/--
A bicomplex map \(f:K\to L\) induces the finite-product map whose coordinate \(r\) is
\(f_{n-r,r}^{\mathrm{unop}}\), from the cells of \(L\) to those of \(K\).
-/
def termsMap (f : K ⟶ L) (p : ℕ) (n : ℤ) : terms L p n ⟶ terms K p n :=
  Pi.map (fun r : Fin p => ((f.f (n - (r : ℤ))).f (r : ℤ)).unop)

@[reassoc]
theorem termsMap_π (f : K ⟶ L) (p : ℕ) (n : ℤ) (r : Fin p) :
    termsMap f p n ≫ Pi.π (fun s : Fin p => cell K n (s : ℕ)) r =
      Pi.π (fun s : Fin p => cell L n (s : ℕ)) r ≫ ((f.f (n - (r : ℤ))).f (r : ℤ)).unop :=
  Pi.map_π _ r

include hK hL in
/--
The total map \(T(L)\to T(K)\) commutes with the finite projections and the corresponding finite-product maps.
-/
@[reassoc]
theorem totalMap_projection (f : K ⟶ L) (p : ℕ) (n : ℤ) :
    (oppositeTotalMap f).f n ≫ πK p n = πL p n ≫ termsMap f p n := by
  apply Pi.hom_ext
  intro r
  rw [Category.assoc, hK, Category.assoc, termsMap_π, ← Category.assoc, hL]
  exact oppositeTotalMap_projection f _ _ n (by omega)

include hK hL in
private theorem kernel_preserved (f : K ⟶ L) (p : ℕ) (n : ℤ) :
    (kernel.ι (πL p n) ≫ (oppositeTotalMap f).f n) ≫ πK p n = 0 := by
  rw [Category.assoc, totalMap_projection πK hK πL hL, ← Category.assoc,
    kernel.condition, zero_comp]

/--
A bicomplex map \(K\to L\) induces a map of the differential-stable prefix kernel complexes from \(L\) to \(K\).
-/
def kernelMap (f : K ⟶ L) (p : ℕ) :
    kernelComplex L πL hL zL p ⟶ kernelComplex K πK hK zK p :=
  gradedKernelComplexMap L.oppositeTotalComplex (terms L p) (πL p) (kernel_d L πL hL zL p)
    (terms K p) (πK p) (kernel_d K πK hK zK p) (oppositeTotalMap f)
    (by exact kernel_preserved πK hK πL hL f p)

/--
The kernel square induces the quotient map \(P_p(L)\to P_p(K)\).
-/
def quotientMap (f : K ⟶ L) (p : ℕ) :
    quotientComplex L πL hL zL p ⟶ quotientComplex K πK hK zK p :=
  gradedKernelQuotientMap L.oppositeTotalComplex (terms L p) (πL p) (kernel_d L πL hL zL p)
    (terms K p) (πK p) (kernel_d K πK hK zK p) (oppositeTotalMap f)
    (by exact kernel_preserved πK hK πL hL f p)

@[reassoc]
theorem kernelMap_inclusion (f : K ⟶ L) (p : ℕ) :
    kernelMap πK hK zK πL hL zL f p ≫ kernelInclusion K πK hK zK p =
      kernelInclusion L πL hL zL p ≫ oppositeTotalMap f :=
  gradedKernelComplexMap_inclusion L.oppositeTotalComplex (terms L p) (πL p)
    (kernel_d L πL hL zL p) (terms K p) (πK p) (kernel_d K πK hK zK p)
    (oppositeTotalMap f) (kernel_preserved πK hK πL hL f p)

@[reassoc]
theorem quotientMap_projection (f : K ⟶ L) (p : ℕ) :
    quotientProjection L πL hL zL p ≫ quotientMap πK hK zK πL hL zL f p =
      oppositeTotalMap f ≫ quotientProjection K πK hK zK p :=
  gradedKernelQuotientMap_projection L.oppositeTotalComplex (terms L p) (πL p)
    (kernel_d L πL hL zL p) (terms K p) (πK p) (kernel_d K πK hK zK p)
    (oppositeTotalMap f) (kernel_preserved πK hK πL hL f p)

@[reassoc]
theorem quotientMap_transition (f : K ⟶ L) {p q : ℕ} (hpq : p ≤ q) :
    quotientMap πK hK zK πL hL zL f q ≫ transition K πK hK zK hpq =
      transition L πL hL zL hpq ≫ quotientMap πK hK zK πL hL zL f p := by
  apply (cancel_epi (quotientProjection L πL hL zL q)).1
  rw [← Category.assoc, quotientMap_projection, Category.assoc, transition_projection,
    ← Category.assoc, transition_projection, quotientMap_projection]

/--
The quotient maps induced by \(K\to L\) form a natural transformation between their inverse-prefix towers, from the
tower of \(L\) to that of \(K\).
-/
def towerMap (f : K ⟶ L) : tower L πL hL zL ⟶ tower K πK hK zK :=
  NatTrans.ofOpSequence (fun p => quotientMap πK hK zK πL hL zL f p) (fun p => by
    simpa only [tower_map] using (quotientMap_transition πK hK zK πL hL zL f (Nat.le_succ p)).symm)

@[simp]
theorem towerMap_app (f : K ⟶ L) (p : ℕ) :
    (towerMap πK hK zK πL hL zL f).app (op p) = quotientMap πK hK zK πL hL zL f p := rfl

@[reassoc]
theorem towerMap_projection (f : K ⟶ L) (p : ℕ) :
    quotientProjection L πL hL zL p ≫ (towerMap πK hK zK πL hL zL f).app (op p) =
      oppositeTotalMap f ≫ quotientProjection K πK hK zK p :=
  quotientMap_projection πK hK zK πL hL zL f p

@[simp]
theorem quotientMap_id (p : ℕ) : quotientMap πK hK zK πK hK zK (𝟙 K) p = 𝟙 _ := by
  apply (cancel_epi (quotientProjection K πK hK zK p)).1
  rw [quotientMap_projection, oppositeTotalMap_id, Category.id_comp, Category.comp_id]

@[simp]
theorem towerMap_id : towerMap πK hK zK πK hK zK (𝟙 K) = 𝟙 _ := by
  apply NatTrans.ext
  intro p
  change quotientMap πK hK zK πK hK zK (𝟙 K) p.unop = 𝟙 _
  exact quotientMap_id πK hK zK p.unop

variable
  (πM : ∀ p n, M.oppositeTotalComplex.X n ⟶ terms M p n)
  (hM : ∀ p n (r : Fin p), πM p n ≫ Pi.π (fun s : Fin p => cell M n (s : ℕ)) r =
    M.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega))
  (zM : ∀ q r : ℤ, r < 0 → IsZero ((M.X q).X r))

theorem quotientMap_comp (f : K ⟶ L) (g : L ⟶ M) (p : ℕ) :
    quotientMap πK hK zK πM hM zM (f ≫ g) p =
      quotientMap πL hL zL πM hM zM g p ≫ quotientMap πK hK zK πL hL zL f p := by
  apply (cancel_epi (quotientProjection M πM hM zM p)).1
  calc
    _ = oppositeTotalMap (f ≫ g) ≫ quotientProjection K πK hK zK p :=
      quotientMap_projection πK hK zK πM hM zM (f ≫ g) p
    _ = oppositeTotalMap g ≫ (oppositeTotalMap f ≫ quotientProjection K πK hK zK p) := by
      rw [oppositeTotalMap_comp, Category.assoc]
    _ = oppositeTotalMap g ≫
        (quotientProjection L πL hL zL p ≫ quotientMap πK hK zK πL hL zL f p) := by
      rw [quotientMap_projection πK hK zK πL hL zL f p]
    _ = (quotientProjection M πM hM zM p ≫ quotientMap πL hL zL πM hM zM g p) ≫
        quotientMap πK hK zK πL hL zL f p := by
      rw [← Category.assoc, quotientMap_projection πL hL zL πM hM zM g p]
    _ = _ := Category.assoc _ _ _

theorem towerMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    towerMap πK hK zK πM hM zM (f ≫ g) =
      towerMap πL hL zL πM hM zM g ≫ towerMap πK hK zK πL hL zL f := by
  apply NatTrans.ext
  intro p
  change quotientMap πK hK zK πM hM zM (f ≫ g) p.unop =
    quotientMap πL hL zL πM hM zM g p.unop ≫ quotientMap πK hK zK πL hL zL f p.unop
  exact quotientMap_comp πK hK zK πL hL zL πM hM zM f g p.unop

end Maps

end HomologicalComplex₂.ProductTotalPrefix
