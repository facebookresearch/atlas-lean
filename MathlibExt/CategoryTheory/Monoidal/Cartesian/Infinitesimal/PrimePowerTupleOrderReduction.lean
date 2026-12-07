/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerTupleOrderStrata

/-!
# Modulus reduction of prime-power tuple disks

Reduction of a higher tuple is the native tuple lift of its reduced coordinates.
Its image is detected by the source-threshold ideal in the smaller ring. Coefficients
of multiples of the threshold generator lift independently, and the tuple-ideal
comparison makes their source multiples satisfy all mixed-word equations.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj AddMonObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {p : ℕ}

local notation "A[" p "," e "]" => ZMod (p ^ e)
local notation "D[" p "," e "," k "," r "]" => higherInfinitesimalsTuple A[p,e] k r
local notation "J[" p "," e "," k "]" =>
  Ideal.span { (p : A[p,e]) ^ (e ⌈/⌉ (k + 1)) }

variable {e : ℕ} [CommRingObj (C := Type) A[p,e]]
  (he : 0 < e) (hp : p.Prime)
  (hmul : ∀ a b : A[p,e], μ[A[p,e]] (a, b) = a * b)
  (hz : ∀ a : A[p,e], (0 : A[p,e] ⟶ A[p,e]) a = 0)

include he hp hmul hz in
private theorem coordinate_mem (k r : ℕ) (x : D[p,e,k,r]) (i : Fin r) :
    coord A[p,e] k r i x ∈ J[p,e,k] := by
  let E := primePowerTupleIdealIso hmul hz hp he k r
  have h := (Pi.π (fun _ : Fin r ↦ (J[p,e,k] : Type)) i (E.hom x)).property
  rwa [primePowerTupleIdealIso_hom_coord hmul hz hp he] at h

private def liftIdealFamily {T : Type} (k r : ℕ) (a : Fin r → (T ⟶ (J[p,e,k] : Type))) :
    T ⟶ D[p,e,k,r] := Pi.lift a ≫ (primePowerTupleIdealIso hmul hz hp he k r).inv

private theorem liftIdealFamily_coord {T : Type} (k r : ℕ)
    (a : Fin r → (T ⟶ (J[p,e,k] : Type))) (x : T) (i : Fin r) :
    coord A[p,e] k r i (liftIdealFamily he hp hmul hz k r a x) = (a i x).val := by
  change coord A[p,e] k r i ((primePowerTupleIdealIso hmul hz hp he k r).inv (Pi.lift a x)) = _
  rw [primePowerTupleIdealIso_inv_coord, Types.pi_lift_π_apply]

variable {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
  [CommRingObj (C := Type) A[p,n]] [CommRingObj (C := Type) A[p,m]]
  (hmulN : ∀ a b : A[p,n], μ[A[p,n]] (a, b) = a * b)
  (hzeroN : ∀ a : A[p,n], (0 : A[p,n] ⟶ A[p,n]) a = 0)
  (hmulM : ∀ a b : A[p,m], μ[A[p,m]] (a, b) = a * b)
  (hzeroM : ∀ a : A[p,m], (0 : A[p,m] ⟶ A[p,m]) a = 0)

local notation "red[" p "," m "," h "]" => ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m))

omit [CommRingObj A[p,m]] in
include hm hp hmulN hzeroN in
private theorem reduced_mem (k r : ℕ) (i : Fin r) (x : D[p,n,k,r]) :
    red[p,m,hmn] (coord A[p,n] k r i x) ∈ J[p,m,k] := by
  let a := coord A[p,n] k r i x
  have hn : 0 < n := hm.trans_le hmn
  have ha := coordinate_mem hn hp hmulN hzeroN k r x i
  have hpw : a ^ (k + 1) = 0 :=
    (higherInfinitesimals.zmod_primePow_pow_eq_zero_iff_dvd hp hn (Nat.succ_pos k) a).2
      (Ideal.mem_span_singleton.mp ha)
  apply Ideal.mem_span_singleton.mpr
    ((higherInfinitesimals.zmod_primePow_pow_eq_zero_iff_dvd hp hm (Nat.succ_pos k) _).1 ?_)
  rw [← map_pow, hpw, map_zero]

/-- The native tuple lift of literal `ZMod.castHom` on the original coordinates.
The target tuple-ideal comparison supplies the full word equations. -/
def primePowerTupleReduction (k r : ℕ) : D[p,n,k,r] ⟶ D[p,m,k,r] :=
  lift A[p,m] k r (fun i ↦ coord A[p,n] k r i ≫ ↾fun a ↦ red[p,m,hmn] a) (by
    let a (i : Fin r) : D[p,n,k,r] ⟶ (J[p,m,k] : Type) :=
      ↾fun x ↦ ⟨red[p,m,hmn] (coord A[p,n] k r i x), reduced_mem hp hm hmn hmulN hzeroN k r i x⟩
    let f := liftIdealFamily hm hp hmulM hzeroM k r a
    have h (i : Fin r) : f ≫ coord A[p,m] k r i = coord A[p,n] k r i ≫ ↾fun u ↦ red[p,m,hmn] u :=
      ConcreteCategory.ext_apply (fun x ↦ liftIdealFamily_coord hm hp hmulM hzeroM k r a x i)
    intro w
    simp_rw [← h]
    exact prod_coord A[p,m] k r f w)

/-- The coordinate of the actual reduced tuple is the native residue reduction
of the original coordinate. -/
theorem primePowerTupleReduction_coord (k r : ℕ) (x : D[p,n,k,r]) (i : Fin r) :
    coord A[p,m] k r i (primePowerTupleReduction hp hm hmn hmulN hzeroN hmulM hzeroM k r x) =
      red[p,m,hmn] (coord A[p,n] k r i x) := by
  have h : primePowerTupleReduction hp hm hmn hmulN hzeroN hmulM hzeroM k r ≫
      coord A[p,m] k r i = coord A[p,n] k r i ≫ ↾fun a ↦ red[p,m,hmn] a := by
    unfold primePowerTupleReduction
    exact lift_coord _ _ _ _ _ _
  exact congrArg (fun g : D[p,n,k,r] ⟶ A[p,m] ↦ g x) h

/-- The image in the actual target tuple locus consists of the tuples whose every
coordinate is in the smaller residue ring's ideal at the source threshold. -/
theorem mem_range_primePowerTupleReduction_iff (k r : ℕ) (y : D[p,m,k,r]) :
    y ∈ Set.range (primePowerTupleReduction hp hm hmn hmulN hzeroN hmulM hzeroM k r) ↔
      ∀ i, coord A[p,m] k r i y ∈ Ideal.span { (p : A[p,m]) ^ (n ⌈/⌉ (k + 1)) } := by
  classical
  let v := n ⌈/⌉ (k + 1)
  have hgen : red[p,m,hmn] ((p : A[p,n]) ^ v) = (p : A[p,m]) ^ v := by rw [map_pow, map_natCast]
  constructor
  · rintro ⟨x, rfl⟩ i
    rw [primePowerTupleReduction_coord, Ideal.mem_span_singleton]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (coordinate_mem (hm.trans_le hmn) hp hmulN hzeroN k r x i)
    refine ⟨red[p,m,hmn] c, ?_⟩
    rw [hc, map_mul, hgen]
  · intro hy
    choose c hc using fun i ↦ Ideal.mem_span_singleton.mp (hy i)
    choose d hd using fun i ↦ ZMod.castHom_surjective (Nat.pow_dvd_pow p hmn) (c i)
    let a (i : Fin r) : J[p,n,k] :=
      ⟨(p : A[p,n]) ^ v * d i, Ideal.mem_span_singleton.mpr ⟨d i, rfl⟩⟩
    let f := liftIdealFamily (hm.trans_le hmn) hp hmulN hzeroN k r
      (fun i : Fin r ↦ (↾fun _ : PUnit ↦ a i))
    refine ⟨f PUnit.unit, ?_⟩
    let g : PUnit ⟶ D[p,m,k,r] := ↾fun _ ↦ y
    have he : f ≫ primePowerTupleReduction hp hm hmn hmulN hzeroN hmulM hzeroM k r = g := by
      apply higherInfinitesimalsTuple.hom_ext
      intro i
      apply ConcreteCategory.ext_apply
      rintro ⟨⟩
      change coord A[p,m] k r i (primePowerTupleReduction hp hm hmn hmulN hzeroN hmulM hzeroM
        k r (f PUnit.unit)) = coord A[p,m] k r i y
      rw [primePowerTupleReduction_coord]
      have hi : coord A[p,n] k r i (f PUnit.unit) = (a i).val :=
        liftIdealFamily_coord (hm.trans_le hmn) hp hmulN hzeroN k r _ PUnit.unit i
      rw [hi]
      change red[p,m,hmn] ((p : A[p,n]) ^ v * d i) = _
      rw [map_mul, hgen, hd, ← hc]
    exact congrArg (fun q : PUnit ⟶ D[p,m,k,r] ↦ q PUnit.unit) he

/-- At or above the target exponent the image is exactly the tuples with all
coordinates zero. The criterion includes the empty family of coordinates. -/
theorem mem_range_primePowerTupleReduction_iff_zero (k r : ℕ)
    (h : m ≤ n ⌈/⌉ (k + 1)) (y : D[p,m,k,r]) :
    y ∈ Set.range (primePowerTupleReduction hp hm hmn hmulN hzeroN hmulM hzeroM k r) ↔
      ∀ i, coord A[p,m] k r i y = 0 := by
  have hzero : (p : A[p,m]) ^ (n ⌈/⌉ (k + 1)) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact Nat.pow_dvd_pow p h
  simp only [mem_range_primePowerTupleReduction_iff, hzero, Ideal.mem_span_singleton, zero_dvd_iff]

end CategoryTheory.higherInfinitesimalsTuple
