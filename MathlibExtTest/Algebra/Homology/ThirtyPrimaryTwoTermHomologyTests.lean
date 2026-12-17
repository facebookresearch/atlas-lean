/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.Algebra.Homology.PrimaryOperators.ChainMapNaturality
public import MathlibExtTest.Algebra.Homology.ThreePrimaryThirtyKernelTests
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Tactic

/-!
# Integral nonflat two-term primary homology over the cyclic group of order thirty

The original $\mathbb Z$-module $V=\mathbb Z/30$ gives the two-term complex
$V\xrightarrow{6}V$. Its two positions are indexed by `false` and `true`,
representing degrees zero and one. The integer operators commute with this
original differential. The labels $2,3,5$ give actual native primary kernel
subcomplexes. The 2- and 3-primary differentials are zero and retain nonzero
classes from the original elements $15$ and $10$ in both degrees.
The 5-primary differential is an isomorphism, so that factor is acyclic.
The original coefficient module is not flat over $\mathbb Z$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex.PrimaryOperators

namespace ThirtyPrimaryTwoTermHomologyTests

abbrev V := ZMod 30

/-- **The original two-position cochain shape has one edge.** Its sole
allowed nonzero differential goes from `false` to `true`, representing
degrees zero and one. There are no two adjacent edges.

Source: derived here.
-/
def shape : ComplexShape Bool where
  Rel i j := i = false ∧ j = true
  next_eq h k := h.2.trans k.2.symm
  prev_eq h k := h.1.trans k.1.symm

/-- **The original integral two-term complex has differential six.** Both
original cells are $\mathbb Z/30$, and the sole nonzero differential is
multiplication by $6$. The shape itself makes every twofold differential zero.

Source: derived here.
-/
def K : HomologicalComplex (ModuleCat ℤ) shape where
  X _ := ModuleCat.of ℤ V
  d i j := if i = false ∧ j = true then
    ModuleCat.ofHom ((6 : ℤ) • (LinearMap.id : V →ₗ[ℤ] V)) else 0
  shape i j h := if_neg h
  d_comp_d' i j k hij hjk := by
    have h : (true : Bool) = false := hij.2.symm.trans hjk.1
    cases h

/-- **Actual original integer chain action on the two-term complex.**
Integer multiplication acts on each original cell and commutes with its
differential because the differential is $\mathbb Z$-linear.

Let $K=(\mathbb Z/30\xrightarrow{6}\mathbb Z/30)$ be the original two-term complex of integer
modules. Write $K_a$ for its native kernel subcomplex under integer multiplication by $a$.

Source: derived here.
-/
def ρ : ℤ →+* End K :=
  actionOfDegrees K (fun _ => Int.castRingHom (Module.End ℤ V))
    (fun a i j x => (K.d i j).hom.map_smul' a x)

private theorem primary_zero_d (a : ℤ) (ha : a = 2 ∨ a = 3) (i j : Bool) :
    (primaryKernel K ρ a).d i j = 0 := by
  ext x
  apply (ModuleCat.mono_iff_injective (kernelDegreeIso K ρ a j).hom).1 (by infer_instance)
  rw [map_zero, kernelDegreeIso_d]
  apply Subtype.ext
  change K.d i j ((kernelDegreeIso K ρ a i).hom x : V) = 0
  by_cases hij : i = false ∧ j = true
  · simp only [K, if_pos hij]
    change (6 : ℤ) • ((kernelDegreeIso K ρ a i).hom x : V) = 0
    rcases ha with rfl | rfl
    · have hx : (2 : ℤ) • ((kernelDegreeIso K ρ 2 i).hom x : V) = 0 :=
        ((kernelDegreeIso K ρ 2 i).hom x).property
      calc
        (6 : ℤ) • ((kernelDegreeIso K ρ 2 i).hom x : V) =
            (3 : ℤ) • ((2 : ℤ) • ((kernelDegreeIso K ρ 2 i).hom x : V)) :=
          mul_smul (3 : ℤ) (2 : ℤ) _
        _ = 0 := by rw [hx, smul_zero]
    · have hx : (3 : ℤ) • ((kernelDegreeIso K ρ 3 i).hom x : V) = 0 :=
        ((kernelDegreeIso K ρ 3 i).hom x).property
      calc
        (6 : ℤ) • ((kernelDegreeIso K ρ 3 i).hom x : V) =
            (2 : ℤ) • ((3 : ℤ) • ((kernelDegreeIso K ρ 3 i).hom x : V)) :=
          mul_smul (2 : ℤ) (3 : ℤ) _
        _ = 0 := by rw [hx, smul_zero]
  · simp only [K, if_neg hij, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- **Actual 2- and 3-primary homology charts retain the original kernel cells.**
For $a=2$ or $a=3$, both differentials of the actual primary subcomplex are
zero. Native zero-differential homology data and the actual kernel chart
identify each homology object with its original degree kernel.

Let $K=(\mathbb Z/30\xrightarrow{6}\mathbb Z/30)$ be the original two-term complex of integer
modules. Write $K_a$ for its native kernel subcomplex under integer multiplication by $a$.

Source: derived here.
-/
def primaryHomologyIso (a : ℤ) (ha : a = 2 ∨ a = 3) (j : Bool) :
    (primaryKernel K ρ a).homology j ≅
      ModuleCat.of ℤ (LinearMap.CoprimeOperators.kernel (degreeAction K ρ j) a) :=
  (ShortComplex.HomologyData.ofZeros ((primaryKernel K ρ a).sc j)
      (by exact primary_zero_d a ha _ _) (by exact primary_zero_d a ha _ _)).left.homologyIso ≪≫
    kernelDegreeIso K ρ a j

/-- **The original element fifteen lies in each 2-primary degree kernel.**
Multiplication by $2$ kills $15\in\mathbb Z/30$ in both original cells.

Let $K=(\mathbb Z/30\xrightarrow{6}\mathbb Z/30)$ be the original two-term complex of integer
modules. Write $K_a$ for its native kernel subcomplex under integer multiplication by $a$.

Source: derived here.
-/
def twoCoefficient (j : Bool) :
    LinearMap.CoprimeOperators.kernel (degreeAction K ρ j) (2 : ℤ) :=
  ⟨15, by change (2 : ℤ) • (15 : V) = 0; norm_num [zsmul_eq_mul]⟩

/-- **The original element ten lies in each 3-primary degree kernel.**
Multiplication by $3$ kills $10\in\mathbb Z/30$ in both original cells.

Let $K=(\mathbb Z/30\xrightarrow{6}\mathbb Z/30)$ be the original two-term complex of integer
modules. Write $K_a$ for its native kernel subcomplex under integer multiplication by $a$.

Source: derived here.
-/
def threeCoefficient (j : Bool) :
    LinearMap.CoprimeOperators.kernel (degreeAction K ρ j) (3 : ℤ) :=
  ⟨10, by change (3 : ℤ) • (10 : V) = 0; norm_num [zsmul_eq_mul]⟩

/-- **Actual original 2-primary homology class in either degree.** The
native zero-differential chart sends the original element $15$ to an actual
homology class of the primary kernel subcomplex.

Let $K=(\mathbb Z/30\xrightarrow{6}\mathbb Z/30)$ be the original two-term complex of integer
modules. Write $K_a$ for its native kernel subcomplex under integer multiplication by $a$.

Source: derived here.
-/
def twoClass (j : Bool) : (primaryKernel K ρ (2 : ℤ)).homology j :=
  (primaryHomologyIso 2 (Or.inl rfl) j).inv (twoCoefficient j)

/-- **Actual original 3-primary homology class in either degree.** The
native zero-differential chart sends the original element $10$ to an actual
homology class of the primary kernel subcomplex.

Let $K=(\mathbb Z/30\xrightarrow{6}\mathbb Z/30)$ be the original two-term complex of integer
modules. Write $K_a$ for its native kernel subcomplex under integer multiplication by $a$.

Source: derived here.
-/
def threeClass (j : Bool) : (primaryKernel K ρ (3 : ℤ)).homology j :=
  (primaryHomologyIso 3 (Or.inr rfl) j).inv (threeCoefficient j)

/-- **The original 2-primary class is nonzero in both degrees.** Its native
homology chart reads the original nonzero element $15\in\mathbb Z/30$.

Let $K=(\mathbb Z/30\xrightarrow{6}\mathbb Z/30)$ be the original two-term complex of integer
modules. Write $K_a$ for its native kernel subcomplex under integer multiplication by $a$.

Source: derived here.
-/
theorem twoClass_ne_zero (j : Bool) : twoClass j ≠ 0 := by
  intro h
  have hc : twoCoefficient j = 0 := by
    apply (ModuleCat.mono_iff_injective (primaryHomologyIso 2 (Or.inl rfl) j).inv).1
      (by infer_instance)
    simpa only [twoClass, map_zero] using h
  have hv := congrArg Subtype.val hc
  norm_num [twoCoefficient] at hv

/-- **The original 3-primary class is nonzero in both degrees.** Its native
homology chart reads the original nonzero element $10\in\mathbb Z/30$.

Let $K=(\mathbb Z/30\xrightarrow{6}\mathbb Z/30)$ be the original two-term complex of integer
modules. Write $K_a$ for its native kernel subcomplex under integer multiplication by $a$.

Source: derived here.
-/
theorem threeClass_ne_zero (j : Bool) : threeClass j ≠ 0 := by
  intro h
  have hc : threeCoefficient j = 0 := by
    apply (ModuleCat.mono_iff_injective (primaryHomologyIso 3 (Or.inr rfl) j).inv).1
      (by infer_instance)
    simpa only [threeClass, map_zero] using h
  have hv := congrArg Subtype.val hc
  norm_num [threeCoefficient] at hv

private theorem five_d_eq : (primaryKernel K ρ (5 : ℤ)).d false true =
    (kernelDegreeIso K ρ 5 false).hom ≫ (kernelDegreeIso K ρ 5 true).inv := by
  apply (cancel_mono (kernelDegreeIso K ρ 5 true).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [kernelDegreeIso_d]
  apply Subtype.ext
  change (6 : ℤ) • ((kernelDegreeIso K ρ 5 false).hom x : V) =
    ((kernelDegreeIso K ρ 5 false).hom x : V)
  have hx : (5 : ℤ) • ((kernelDegreeIso K ρ 5 false).hom x : V) = 0 :=
    ((kernelDegreeIso K ρ 5 false).hom x).property
  calc
    (6 : ℤ) • ((kernelDegreeIso K ρ 5 false).hom x : V) =
        (5 : ℤ) • ((kernelDegreeIso K ρ 5 false).hom x : V) +
          (1 : ℤ) • ((kernelDegreeIso K ρ 5 false).hom x : V) := add_smul _ _ _
    _ = _ := by rw [hx, one_smul, zero_add]

private instance five_d_isIso : IsIso ((primaryKernel K ρ (5 : ℤ)).d false true) := by
  rw [five_d_eq]
  infer_instance

private theorem prev_false : shape.prev false = false :=
  shape.prev_eq_self' false (by intro i; simp [shape])

private theorem next_false : shape.next false = true := shape.next_eq' ⟨rfl, rfl⟩

private theorem prev_true : shape.prev true = false := shape.prev_eq' ⟨rfl, rfl⟩

private theorem next_true : shape.next true = true :=
  shape.next_eq_self' true (by intro i; simp [shape])

/-- **The actual 5-primary factor is acyclic.** On its original cells,
$5x=0$ makes the differential $6x=x$. The actual primary differential is
therefore an isomorphism, and both native homology objects are zero.

Let $K=(\mathbb Z/30\xrightarrow{6}\mathbb Z/30)$ be the original two-term complex of integer
modules. Write $K_a$ for its native kernel subcomplex under integer multiplication by $a$.

Source: derived here.
-/
theorem five_acyclic (j : Bool) : IsZero ((primaryKernel K ρ (5 : ℤ)).homology j) := by
  let Q := primaryKernel K ρ (5 : ℤ)
  cases j with
  | false =>
      let S := Q.sc' false false true
      have hs : S.Exact := by
        apply (ShortComplex.moduleCat_exact_iff S).2
        intro x hx
        have hx0 : x = 0 :=
          (ModuleCat.mono_iff_injective (Q.d false true)).1 (by infer_instance)
            (by simpa only [map_zero] using hx)
        refine ⟨0, ?_⟩
        rw [map_zero, hx0]
      have hz : IsZero S.homology := by
        simpa only [← ShortComplex.exact_iff_isZero_homology] using hs
      exact IsZero.of_iso hz
        (Q.homologyIsoSc' false false true prev_false next_false)
  | true =>
      let S := Q.sc' false true true
      have hs : S.Exact := by
        apply (ShortComplex.moduleCat_exact_iff S).2
        intro x _
        refine ⟨(asIso (Q.d false true)).inv x, ?_⟩
        exact congrArg (fun f => f x) (asIso (Q.d false true)).inv_hom_id
      have hz : IsZero S.homology := by
        simpa only [← ShortComplex.exact_iff_isZero_homology] using hs
      exact IsZero.of_iso hz
        (Q.homologyIsoSc' false true true prev_true next_true)

/-- **The original integral coefficient module is genuinely nonflat.**
If $\mathbb Z/30$ were flat over $\mathbb Z$, multiplication by the regular
integer $30$ would be injective. It kills the original nonzero element $1$.

Source: derived here.
-/
theorem coefficient_not_flat : ¬ Module.Flat ℤ V := by
  intro h
  letI := h
  have hr : IsRegular (30 : ℤ) :=
    ⟨fun x y hxy => by nlinarith, fun x y hxy => by nlinarith⟩
  have hi : IsSMulRegular V (30 : ℤ) := Module.Flat.isSMulRegular_of_isRegular hr
  have hz : (30 : ℤ) • (1 : V) = (30 : ℤ) • (0 : V) := by norm_num [zsmul_eq_mul]
  have h1 := hi hz
  norm_num at h1

/-- **The whole original two-term homology has the actual three-primary comparison.**
The labels $2,3,5$ are pairwise coprime and their product $30$ acts by zero
on both original cells. The general whole-complex theorem therefore gives
the native finite-biproduct comparison in each original degree.

Let $K=(\mathbb Z/30\xrightarrow{6}\mathbb Z/30)$ be the original two-term complex of integer
modules. Write $K_a$ for its native kernel subcomplex under integer multiplication by $a$.

Source: derived here.
-/
def originalHomologyComparison (j : Bool) : K.homology j ≅
    ⨁ fun i => (primaryKernel K ρ (ThreePrimaryThirtyKernelTests.labels i)).homology j :=
  wholeHomologyIso K ρ ThreePrimaryThirtyKernelTests.labels
    ThreePrimaryThirtyKernelTests.labels_pairwise (by
      intro i
      rw [ThreePrimaryThirtyKernelTests.labels_product]
      apply LinearMap.ext
      intro x
      change (30 : ℤ) • (x : V) = 0
      norm_num [zsmul_eq_mul]) j

example : twoClass false ≠ 0 := twoClass_ne_zero false
example : twoClass true ≠ 0 := twoClass_ne_zero true
example : threeClass false ≠ 0 := threeClass_ne_zero false
example : threeClass true ≠ 0 := threeClass_ne_zero true
example : IsZero ((primaryKernel K ρ (5 : ℤ)).homology false) := five_acyclic false
example : IsZero ((primaryKernel K ρ (5 : ℤ)).homology true) := five_acyclic true
example : ¬ Module.Flat ℤ V := coefficient_not_flat
example : K.d false true = ModuleCat.ofHom ((6 : ℤ) • (LinearMap.id : V →ₗ[ℤ] V)) := rfl

end ThirtyPrimaryTwoTermHomologyTests
