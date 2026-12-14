/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalPrefixDegree
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Linear.Basic
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.Ring

/-!
# Successor-prefix kernels as shifted cochain rows

Let \(C\) be abelian and \(K\) an integer chain bicomplex in
\(C^{\mathrm{op}}\), zero in negative resolution degrees, whose total
exists. Set \(T(K)=(K.\mathrm{total})^{\mathrm{unop}}\) and
\(X_{n,r}=((K_{n-r})_r)^{\mathrm{unop}}\). The quotient \(P_p\) records
the first \(p\) resolution coordinates of \(T(K)\).
Write \(\chi_p:P_{p+1}\to P_p\) for its successor transition and
\(R_p=((K.\mathrm{flip})_p)^{\mathrm{unop}}\) for the cochain row.

The degree chart identifies \((\ker\chi_p)_n\) with the last coordinate
\(X_{n,p}\). Lower resolution coordinates of the kernel inclusion vanish.
Multiplication by the phase \((-1)^{pn}\) then gives a cochain isomorphism
\(\ker\chi_p\cong R_p[-p]\), preserving the kernel inclusion and the last
coordinate readout.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂.ProductTotalPrefix

variable {C : Type u} [Category.{v} C] [Abelian C]

/--
The map \(X_p\to\prod_{r<p+1}X_r\) has the identity in the last coordinate and zero in every other coordinate.
-/
def lastInsertion (p : ℕ) (X : Fin (p + 1) → C) : X (Fin.last p) ⟶ ∏ᶜ X :=
  Pi.lift (fun r => if h : r = Fin.last p then eqToHom (congrArg X h.symm) else 0)

@[reassoc]
theorem lastInsertion_last (p : ℕ) (X : Fin (p + 1) → C) :
    lastInsertion p X ≫ Pi.π X (Fin.last p) = 𝟙 _ := by
  simp only [lastInsertion, Pi.lift_π, dif_pos rfl, eqToHom_refl]

@[reassoc]
theorem lastInsertion_castSucc (p : ℕ) (X : Fin (p + 1) → C) (i : Fin p) :
    lastInsertion p X ≫ Pi.π X i.castSucc = 0 := by
  have h : i.castSucc ≠ Fin.last p := by
    intro e
    have he := congrArg Fin.val e
    change (i : ℕ) = p at he
    have hi := i.isLt
    omega
  simp only [lastInsertion, Pi.lift_π, dif_neg h]

theorem lastInsertion_forgetLast (p : ℕ) (X : Fin (p + 1) → C) :
    lastInsertion p X ≫ forgetLast p X = 0 := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, forgetLast_π, lastInsertion_castSucc, zero_comp]

/--
If \(k:Y\to\prod_{r<p+1}X_r\) is killed by forgetting the last coordinate, then its last-coordinate projection
followed by insertion equals \(k\).
-/
theorem lastInsertion_kernel_fac (p : ℕ) (X : Fin (p + 1) → C) {Y : C}
    (k : Y ⟶ ∏ᶜ X) (hk : k ≫ forgetLast p X = 0) :
    (k ≫ Pi.π X (Fin.last p)) ≫ lastInsertion p X = k := by
  apply Pi.hom_ext
  intro r
  by_cases h : r = Fin.last p
  · subst r
    simp only [Category.assoc, lastInsertion_last, Category.comp_id]
  · have hr : (r : ℕ) < p := by
      have hb := r.isLt
      have hn : (r : ℕ) ≠ p := by
        intro he
        apply h
        apply Fin.ext
        exact he
      omega
    let i : Fin p := ⟨r, hr⟩
    have hi : i.castSucc = r := Fin.ext rfl
    have hki : k ≫ Pi.π X i.castSucc = 0 := by
      have he := congrArg
        (fun f : Y ⟶ ∏ᶜ (fun j : Fin p => X j.castSucc) =>
          f ≫ Pi.π (fun j : Fin p => X j.castSucc) i) hk
      simpa only [Category.assoc, forgetLast_π, zero_comp] using he
    rw [← hi]
    simp only [Category.assoc, lastInsertion_castSucc, comp_zero, hki]

/--
The kernel of the last-coordinate forgetting map is canonically isomorphic to \(X_p\), through its kernel inclusion
and last projection.
-/
def lastKernelIso (p : ℕ) (X : Fin (p + 1) → C) :
    kernel (forgetLast p X) ≅ X (Fin.last p) where
  hom := kernel.ι (forgetLast p X) ≫ Pi.π X (Fin.last p)
  inv := kernel.lift (forgetLast p X) (lastInsertion p X) (lastInsertion_forgetLast p X)
  hom_inv_id := by
    apply (cancel_mono (kernel.ι (forgetLast p X))).1
    simp only [Category.assoc, kernel.lift_ι, Category.id_comp]
    simpa only [Category.assoc] using
      lastInsertion_kernel_fac p X (kernel.ι (forgetLast p X)) (kernel.condition _)
  inv_hom_id := by
    rw [← Category.assoc, kernel.lift_ι, lastInsertion_last]

variable (K : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (π : ∀ p n, K.oppositeTotalComplex.X n ⟶ terms K p n)
  (hπ : ∀ p n (r : Fin p), π p n ≫ Pi.π (fun s : Fin p => cell K n (s : ℕ)) r =
    K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega))
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))

/--
For a fixed resolution degree \(p\), the cochain row \(R_p\) has terms \((R_p)_q=((K_q)_p)^{\mathrm{unop}}\).
-/
def rowComplex (p : ℕ) : CochainComplex C ℤ := ((K.flip).X (p : ℤ)).unop

@[simp]
theorem rowComplex_d (p : ℕ) (i j : ℤ) :
    (rowComplex K p).d i j = ((K.d j i).f (p : ℤ)).unop := rfl

/--
The degree charts identify \((\ker\chi_p)_n\) with \(X_{n,p}\).
-/
def kernelCellIso (p : ℕ) (n : ℤ) :
    (kernel (transition K π hπ hz (Nat.le_succ p))).X n ≅ cell K n p :=
  PreservesKernel.iso (HomologicalComplex.eval C (.up ℤ) n)
      (transition K π hπ hz (Nat.le_succ p)) ≪≫
    kernel.mapIso _ _ (degreeIso K π hπ hz (p + 1) n) (degreeIso K π hπ hz p n)
      (successor_degreeIso K π hπ hz p n) ≪≫
    lastKernelIso p (fun r : Fin (p + 1) => cell K n (r : ℕ))

@[reassoc]
private theorem kernelEvalIso_hom_ι (p : ℕ) (n : ℤ) :
    (PreservesKernel.iso (HomologicalComplex.eval C (.up ℤ) n)
      (transition K π hπ hz (Nat.le_succ p))).hom ≫
        kernel.ι ((transition K π hπ hz (Nat.le_succ p)).f n) =
      (kernel.ι (transition K π hπ hz (Nat.le_succ p))).f n := by
  let E := HomologicalComplex.eval C (.up ℤ) n
  let f := transition K π hπ hz (Nat.le_succ p)
  change (PreservesKernel.iso E f).hom ≫ kernel.ι (E.map f) = E.map (kernel.ι f)
  apply (cancel_epi (PreservesKernel.iso E f).inv).1
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, PreservesKernel.iso_inv_ι]

@[reassoc]
theorem kernelCellIso_hom (p : ℕ) (n : ℤ) :
    (kernelCellIso K π hπ hz p n).hom =
      (kernel.ι (transition K π hπ hz (Nat.le_succ p))).f n ≫
        coordinate K π hπ hz (p + 1) n (Fin.last p) := by
  calc
    (kernelCellIso K π hπ hz p n).hom =
        ((PreservesKernel.iso (HomologicalComplex.eval C (.up ℤ) n)
          (transition K π hπ hz (Nat.le_succ p))).hom ≫
          (kernel.mapIso _ _ (degreeIso K π hπ hz (p + 1) n)
            (degreeIso K π hπ hz p n) (successor_degreeIso K π hπ hz p n)).hom ≫
          kernel.ι (forgetLast p (fun r : Fin (p + 1) => cell K n (r : ℕ)))) ≫
          Pi.π (fun r : Fin (p + 1) => cell K n (r : ℕ)) (Fin.last p) := by
            simp only [kernelCellIso, Iso.trans_hom, lastKernelIso, Category.assoc]
    _ = ((PreservesKernel.iso (HomologicalComplex.eval C (.up ℤ) n)
          (transition K π hπ hz (Nat.le_succ p))).hom ≫
          (kernel.ι ((transition K π hπ hz (Nat.le_succ p)).f n) ≫
            (degreeIso K π hπ hz (p + 1) n).hom)) ≫
          Pi.π (fun r : Fin (p + 1) => cell K n (r : ℕ)) (Fin.last p) := by
            rw [kernel.mapIso_hom, kernel.map, kernel.lift_ι]
    _ = (kernel.ι (transition K π hπ hz (Nat.le_succ p))).f n ≫
        coordinate K π hπ hz (p + 1) n (Fin.last p) := by
          simpa only [coordinate, Category.assoc] using
            congrArg (fun f => f ≫ (degreeIso K π hπ hz (p + 1) n).hom ≫
              Pi.π (fun r : Fin (p + 1) => cell K n (r : ℕ)) (Fin.last p))
              (kernelEvalIso_hom_ι K π hπ hz p n)

/--
The inclusion of \(\ker\chi_p\) into \(P_{p+1}\) has zero coordinates in every resolution degree \(r<p\).
-/
theorem kernel_low_coordinate (p : ℕ) (n : ℤ) (i : Fin p) :
    (kernel.ι (transition K π hπ hz (Nat.le_succ p))).f n ≫
      coordinate K π hπ hz (p + 1) n i.castSucc = 0 := by
  have h₀ := congrArg (fun f => f.f n)
    (kernel.condition (transition K π hπ hz (Nat.le_succ p)))
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at h₀
  have h := congrArg
    (fun f => f ≫ (degreeIso K π hπ hz p n).hom ≫
      Pi.π (fun j : Fin p => cell K n (j : ℕ)) i) h₀
  simpa only [Category.assoc, successor_degreeIso_assoc, forgetLast_π,
    forgetLast_π_assoc, zero_comp, coordinate] using h

/--
The kernel inclusion, followed by the degree chart and zero extension, gives a graded map \((\ker\chi_p)_n\to
T(K)_n\).
-/
def liftKernel (p : ℕ) (n : ℤ) :
    (kernel (transition K π hπ hz (Nat.le_succ p))).X n ⟶ K.oppositeTotalComplex.X n :=
  (kernel.ι (transition K π hπ hz (Nat.le_succ p))).f n ≫
    (degreeIso K π hπ hz (p + 1) n).hom ≫ fullSection K hz (p + 1) n

theorem liftKernel_quotientProjection (p : ℕ) (n : ℤ) :
    liftKernel K π hπ hz p n ≫ (quotientProjection K π hπ hz (p + 1)).f n =
      (kernel.ι (transition K π hπ hz (Nat.le_succ p))).f n := by
  have h := transitionSection_transition K π hπ hz (le_refl (p + 1)) n
  simp only [transition_id, HomologicalComplex.id_f, Category.comp_id] at h
  simpa only [liftKernel, transitionSection, Category.assoc, Category.comp_id] using
    congrArg (fun f => (kernel.ι (transition K π hπ hz (Nat.le_succ p))).f n ≫ f) h

/--
The last resolution coordinate of this graded lift is the kernel degree chart \((\ker\chi_p)_n\to X_{n,p}\).
-/
theorem liftKernel_last (p : ℕ) (n : ℤ) :
    liftKernel K π hπ hz p n ≫
        K.oppositeTotalProjection (n - (p : ℤ)) (p : ℤ) n (by omega) =
      (kernelCellIso K π hπ hz p n).hom := by
  rw [liftKernel, Category.assoc, Category.assoc, fullSection_projection,
    dif_pos (Nat.lt_succ_self p)]
  exact (kernelCellIso_hom K π hπ hz p n).symm

/--
Every diagonal projection of the graded kernel lift with resolution index \(r<p\) is zero.
-/
theorem liftKernel_projection_low (p : ℕ) (n q : ℤ) (r : ℕ) (hr : r < p)
    (h : q + (r : ℤ) = n) :
    liftKernel K π hπ hz p n ≫ K.oppositeTotalProjection q (r : ℤ) n h = 0 := by
  have hq : q = n - (r : ℤ) := by omega
  subst q
  rw [liftKernel, Category.assoc, Category.assoc, fullSection_projection,
    dif_pos (lt_trans hr (Nat.lt_succ_self p))]
  change (kernel.ι (transition K π hπ hz (Nat.le_succ p))).f n ≫
    coordinate K π hπ hz (p + 1) n (Fin.castSucc ⟨r, hr⟩) = 0
  exact kernel_low_coordinate K π hπ hz p n ⟨r, hr⟩

include hz in
private theorem negativeProjection_zero (q r n : ℤ) (hr : r < 0) (h : q + r = n) :
    K.oppositeTotalProjection q r n h = 0 := by
  have hi : K.ιTotal (.down ℤ) q r n h = 0 := (hz q r hr).eq_zero_of_src _
  simpa only [oppositeTotalProjection, unop_zero] using congrArg Quiver.Hom.unop hi

/--
Through the last-coordinate chart, the kernel differential is the differential of \(R_p\) between degrees \(n-p\)
and \(n+1-p\).
-/
theorem kernelCellIso_d (p : ℕ) (n : ℤ) :
    (kernel (transition K π hπ hz (Nat.le_succ p))).d n (n + 1) ≫
        (kernelCellIso K π hπ hz p (n + 1)).hom =
      (kernelCellIso K π hπ hz p n).hom ≫
        (rowComplex K p).d (n - (p : ℤ)) (n + 1 - (p : ℤ)) := by
  let q := n + 1 - (p : ℤ)
  have hv : liftKernel K π hπ hz p n ≫
      K.oppositeTotalProjection q ((p : ℤ) - 1) n (by dsimp [q]; omega) = 0 := by
    cases p with
    | zero => rw [negativeProjection_zero K hz _ _ _ (by omega) (by dsimp [q]; omega), comp_zero]
    | succ p =>
        have he : (((p + 1 : ℕ) : ℤ) - 1) = (p : ℤ) := by omega
        rw [he]
        exact liftKernel_projection_low K π hπ hz (p + 1) n q p
          (Nat.lt_succ_self p) (by dsimp [q]; omega)
  have hq : q - 1 = n - (p : ℤ) := by dsimp [q]; omega
  calc
    (kernel (transition K π hπ hz (Nat.le_succ p))).d n (n + 1) ≫
        (kernelCellIso K π hπ hz p (n + 1)).hom =
      ((kernel.ι (transition K π hπ hz (Nat.le_succ p))).f n ≫
        (quotientComplex K π hπ hz (p + 1)).d n (n + 1)) ≫
        coordinate K π hπ hz (p + 1) (n + 1) (Fin.last p) := by
          rw [kernelCellIso_hom, ← Category.assoc,
            ← (kernel.ι (transition K π hπ hz (Nat.le_succ p))).comm]
    _ = liftKernel K π hπ hz p n ≫
        ((quotientProjection K π hπ hz (p + 1)).f n ≫
          (quotientComplex K π hπ hz (p + 1)).d n (n + 1)) ≫
        coordinate K π hπ hz (p + 1) (n + 1) (Fin.last p) := by
          simpa only [Category.assoc] using
            congrArg (fun f => (f ≫ (quotientComplex K π hπ hz (p + 1)).d n (n + 1)) ≫
              coordinate K π hπ hz (p + 1) (n + 1) (Fin.last p))
              (liftKernel_quotientProjection K π hπ hz p n).symm
    _ = liftKernel K π hπ hz p n ≫
        (K.oppositeTotalComplex.d n (n + 1) ≫
          (quotientProjection K π hπ hz (p + 1)).f (n + 1)) ≫
        coordinate K π hπ hz (p + 1) (n + 1) (Fin.last p) := by
          rw [(quotientProjection K π hπ hz (p + 1)).comm]
    _ = (liftKernel K π hπ hz p n ≫ K.oppositeTotalComplex.d n (n + 1)) ≫
        K.oppositeTotalProjection q (p : ℤ) (n + 1) (by dsimp [q]; omega) := by
          rw [Category.assoc, quotientProjection_coordinate]
          simp only [Category.assoc, q]
    _ = (kernelCellIso K π hπ hz p n).hom ≫
        (rowComplex K p).d (n - (p : ℤ)) (n + 1 - (p : ℤ)) := by
          rw [Category.assoc, K.oppositeTotal_d_projection q (p : ℤ) n (by dsimp [q]; omega),
            Preadditive.comp_add, Linear.comp_units_smul]
          simp only [← Category.assoc, hv, zero_comp, smul_zero, add_zero, hq,
            liftKernel_last, rowComplex_d]

/--
The degree-\(n\) term of \(R_p[-p]\) is canonically identified with \(X_{n,p}\).
-/
def shiftXIso (p : ℕ) (n : ℤ) :
    ((rowComplex K p)⟦-(p : ℤ)⟧).X n ≅ cell K n p :=
  (rowComplex K p).shiftFunctorObjXIso (-(p : ℤ)) n (n - (p : ℤ)) (by omega)

/--
Transporting the differential of \(R_p[-p]\) through these degree charts gives \((-1)^{-p}\) times the differential
of \(R_p\).
-/
theorem shiftXIso_d (p : ℕ) (n : ℤ) :
    (shiftXIso K p n).inv ≫ ((rowComplex K p)⟦-(p : ℤ)⟧).d n (n + 1) ≫
        (shiftXIso K p (n + 1)).hom =
      (-(p : ℤ)).negOnePow • (rowComplex K p).d (n - (p : ℤ)) (n + 1 - (p : ℤ)) := by
  let R := rowComplex K p
  have ht {i i' j j' : ℤ} (hi : i = i') (hj : j = j') :
      (R.XIsoOfEq hi).inv ≫ R.d i j ≫ (R.XIsoOfEq hj).hom = R.d i' j' := by
    subst i'
    subst j'
    simp
  have h := ht (show n + -(p : ℤ) = n - (p : ℤ) by omega)
    (show n + 1 + -(p : ℤ) = n + 1 - (p : ℤ) by omega)
  simpa only [shiftXIso, CochainComplex.shiftFunctorObjXIso,
    CochainComplex.shiftFunctor_obj_d', Category.assoc, Linear.comp_units_smul,
    Linear.units_smul_comp, R] using congrArg (fun f => (-(p : ℤ)).negOnePow • f) h

/--
The phases satisfy \((-1)^{pn}(-1)^{-p}=(-1)^{p(n+1)}\), the identity required by the shift differential.
-/
theorem phase_step (p : ℕ) (n : ℤ) :
    ((p : ℤ) * n).negOnePow * (-(p : ℤ)).negOnePow = ((p : ℤ) * (n + 1)).negOnePow := by
  rw [Int.negOnePow_neg, ← Int.negOnePow_add]
  congr 1
  ring

/--
The last-coordinate chart, followed by the shift chart and the phase \((-1)^{pn}\), identifies \((\ker\chi_p)_n\)
with \((R_p[-p])_n\).
-/
def kernelShiftDegreeIso (p : ℕ) (n : ℤ) :
    (kernel (transition K π hπ hz (Nat.le_succ p))).X n ≅ ((rowComplex K p)⟦-(p : ℤ)⟧).X n := by
  let a := kernelCellIso K π hπ hz p n ≪≫ (shiftXIso K p n).symm
  let u := ((p : ℤ) * n).negOnePow
  exact
    { hom := u • a.hom
      inv := u • a.inv
      hom_inv_id := by
        rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
          Int.units_mul_self, one_smul, Iso.hom_inv_id]
      inv_hom_id := by
        rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
          Int.units_mul_self, one_smul, Iso.inv_hom_id] }

@[reassoc]
theorem kernelShiftDegreeIso_hom_shiftXIso (p : ℕ) (n : ℤ) :
    (kernelShiftDegreeIso K π hπ hz p n).hom ≫ (shiftXIso K p n).hom =
      ((p : ℤ) * n).negOnePow • (kernelCellIso K π hπ hz p n).hom := by
  simp only [kernelShiftDegreeIso, Iso.trans_hom, Iso.symm_hom,
    Linear.units_smul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/--
The phase-adjusted degree isomorphisms commute with the kernel and shifted-row differentials.
-/
theorem kernelShiftDegreeIso_comm (p : ℕ) (n : ℤ) :
    (kernelShiftDegreeIso K π hπ hz p n).hom ≫ ((rowComplex K p)⟦-(p : ℤ)⟧).d n (n + 1) =
      (kernel (transition K π hπ hz (Nat.le_succ p))).d n (n + 1) ≫
        (kernelShiftDegreeIso K π hπ hz p (n + 1)).hom := by
  apply (cancel_mono (shiftXIso K p (n + 1)).hom).1
  calc
    ((kernelShiftDegreeIso K π hπ hz p n).hom ≫
        ((rowComplex K p)⟦-(p : ℤ)⟧).d n (n + 1)) ≫ (shiftXIso K p (n + 1)).hom =
      ((p : ℤ) * n).negOnePow • ((kernelCellIso K π hπ hz p n).hom ≫
        ((shiftXIso K p n).inv ≫ ((rowComplex K p)⟦-(p : ℤ)⟧).d n (n + 1) ≫
          (shiftXIso K p (n + 1)).hom)) := by
            simp only [kernelShiftDegreeIso, Iso.trans_hom, Iso.symm_hom,
              Linear.units_smul_comp, Category.assoc]
    _ = ((p : ℤ) * n).negOnePow • ((kernelCellIso K π hπ hz p n).hom ≫
        ((-(p : ℤ)).negOnePow • (rowComplex K p).d (n - (p : ℤ)) (n + 1 - (p : ℤ)))) := by
          rw [shiftXIso_d]
    _ = ((p : ℤ) * (n + 1)).negOnePow • ((kernelCellIso K π hπ hz p n).hom ≫
        (rowComplex K p).d (n - (p : ℤ)) (n + 1 - (p : ℤ))) := by
          rw [Linear.comp_units_smul, smul_smul, phase_step]
    _ = ((p : ℤ) * (n + 1)).negOnePow •
        ((kernel (transition K π hπ hz (Nat.le_succ p))).d n (n + 1) ≫
          (kernelCellIso K π hπ hz p (n + 1)).hom) := by rw [← kernelCellIso_d]
    _ = ((kernel (transition K π hπ hz (Nat.le_succ p))).d n (n + 1) ≫
        (kernelShiftDegreeIso K π hπ hz p (n + 1)).hom) ≫
          (shiftXIso K p (n + 1)).hom := by
            simp only [Category.assoc, kernelShiftDegreeIso_hom_shiftXIso,
              Linear.comp_units_smul]

/--
The degree isomorphisms form a cochain isomorphism \(\ker\chi_p\cong R_p[-p]\).
-/
def kernelRowIso (p : ℕ) :
    kernel (transition K π hπ hz (Nat.le_succ p)) ≅ (rowComplex K p)⟦-(p : ℤ)⟧ :=
  HomologicalComplex.Hom.isoOfComponents (kernelShiftDegreeIso K π hπ hz p)
    (fun i j hij => by
      change i + 1 = j at hij
      subst j
      exact kernelShiftDegreeIso_comm K π hπ hz p i)

/--
In each degree, the component of \(\ker\chi_p\cong R_p[-p]\) is the phase-adjusted last-coordinate readout of the
kernel inclusion.
-/
@[reassoc]
theorem kernelRowIso_hom_last (p : ℕ) (n : ℤ) :
    (kernelRowIso K π hπ hz p).hom.f n ≫ (shiftXIso K p n).hom =
      ((p : ℤ) * n).negOnePow •
        ((kernel.ι (transition K π hπ hz (Nat.le_succ p))).f n ≫
          coordinate K π hπ hz (p + 1) n (Fin.last p)) := by
  change (kernelShiftDegreeIso K π hπ hz p n).hom ≫ (shiftXIso K p n).hom = _
  rw [kernelShiftDegreeIso_hom_shiftXIso, kernelCellIso_hom]

end HomologicalComplex₂.ProductTotalPrefix
