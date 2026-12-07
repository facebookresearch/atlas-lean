/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderStrata
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Higher tuple order strata in a fixed prime-power residue ring

The equations defining a native tuple disk include the words supported on a single coordinate.
In a prime-power residue ring these force every coordinate into the same principal ideal.
Conversely a word of length `k+1` in this ideal contains `k+1` factors of its generator,
whether or not its letters repeat, so it vanishes.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj AddMonObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "J[" p "," n "," k "]" =>
  Ideal.span { (p : ZMod (p ^ n)) ^ (n ⌈/⌉ (k + 1)) }

/-- Over a prime-power residue ring, all words of order length vanish exactly when every
coordinate belongs to the ordinary principal ideal at that order's ceiling threshold. -/
theorem words_eq_zero_iff_mem_primePowerIdeal {p n k r : ℕ} (hp : p.Prime) (hn : 0 < n)
    (a : Fin r → ZMod (p ^ n)) :
    (∀ w : Fin (k + 1) → Fin r, (∏ j, a (w j)) = 0) ↔
      ∀ i, a i ∈ J[p,n,k] := by
  constructor
  · intro h i
    have hw := h (fun _ ↦ i)
    have ha : (a i) ^ (k + 1) = 0 := by simpa using hw
    exact Ideal.mem_span_singleton.mpr
      ((higherInfinitesimals.zmod_primePow_pow_eq_zero_iff_dvd hp hn (Nat.succ_pos k) _).mp ha)
  · intro h w
    classical
    let g := (p : ZMod (p ^ n)) ^ (n ⌈/⌉ (k + 1))
    have hg : g ^ (k + 1) = 0 :=
      (higherInfinitesimals.zmod_primePow_pow_eq_zero_iff_dvd hp hn (Nat.succ_pos k) g).mpr dvd_rfl
    choose b hb using fun i ↦ Ideal.mem_span_singleton.mp (h i)
    calc
      (∏ j, a (w j)) = ∏ j, (g * b (w j)) := Finset.prod_congr rfl (fun j _ ↦ hb (w j))
      _ = 0 := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                       Fintype.card_fin, hg, zero_mul]

private theorem prod_apply {S T : Type} [CommRing S] [CommRingObj (C := Type) S]
    (hm : ∀ x y : S, μ[S] (x, y) = x * y) (k : ℕ) (a : Fin (k + 1) → (T ⟶ S)) (t : T) :
    (∏ j, a j) t = ∏ j, a j t := by
  induction k with
  | zero => rw [Fin.prod_univ_one, Fin.prod_univ_one]
  | succ k ih =>
    rw [Fin.prod_univ_succ a, Fin.prod_univ_succ (fun j ↦ a j t), Hom.mul_def]
    change μ[S] (a 0 t, (∏ j : Fin (k + 1), a j.succ) t) = _
    rw [hm, ih]

private theorem zero_apply {S T : Type} [CommRing S] [CommRingObj (C := Type) S]
    (hz : ∀ a : S, (0 : S ⟶ S) a = 0) (t : T) : (0 : T ⟶ S) t = 0 := by
  let f : T ⟶ S := ↾fun _ ↦ 0
  exact (ConcreteCategory.congr_hom (AddMonObj.comp_zero f) t).symm.trans (hz (f t))

variable {p n : ℕ} [CommRingObj (C := Type) (ZMod (p ^ n))]

local notation "A[" p "," n "]" => ZMod (p ^ n)
local notation "D[" p "," n "," k "," r "]" => higherInfinitesimalsTuple A[p,n] k r
local notation "F[" p "," n "," k "," r "]" => (fun _ : Fin r ↦ (J[p,n,k] : Type))
local notation "Q[" p "," n "," k "," r "]" => (∏ᶜ F[p,n,k,r])

variable (hm : ∀ x y : A[p,n], μ[A[p,n]] (x, y) = x * y)
variable (hz : ∀ a : A[p,n], (0 : A[p,n] ⟶ A[p,n]) a = 0)
variable (hp : p.Prime) (hn : 0 < n)

include hm hz hp hn in
private theorem coord_ideal (k r : ℕ) (x : D[p,n,k,r]) (i : Fin r) :
    coord A[p,n] k r i x ∈ J[p,n,k] := by
  apply (words_eq_zero_iff_mem_primePowerIdeal hp hn _).mp ?_ i
  intro w
  have h := prod_coord A[p,n] k r (𝟙 D[p,n,k,r]) w
  simp only [Category.id_comp] at h
  exact (prod_apply hm k _ x).symm.trans
    ((ConcreteCategory.congr_hom h x).trans (zero_apply hz x))

private def toIdeal (k r : ℕ) (i : Fin r) : D[p,n,k,r] ⟶ F[p,n,k,r] i :=
  ↾fun x ↦ ⟨coord A[p,n] k r i x, coord_ideal hm hz hp hn k r x i⟩

private def fromIdeal (k r : ℕ) : Q[p,n,k,r] ⟶ D[p,n,k,r] :=
  lift A[p,n] k r (fun i ↦ ↾fun x ↦ (Pi.π F[p,n,k,r] i x).val) (fun w ↦
    ConcreteCategory.ext_apply fun x ↦ by
      rw [prod_apply hm, zero_apply hz]
      exact (words_eq_zero_iff_mem_primePowerIdeal hp hn _).mpr
        (fun i ↦ (Pi.π F[p,n,k,r] i x).property) w)

private theorem fromIdeal_coord (k r : ℕ) (x : Q[p,n,k,r]) (i : Fin r) :
    coord A[p,n] k r i (fromIdeal hm hz hp hn k r x) = (Pi.π F[p,n,k,r] i x).val :=
  ConcreteCategory.congr_hom (lift_coord A[p,n] k r _ _ i) x

/-- The actual native tuple disk is the indexed product of the carriers of the ordinary
principal ideal at its threshold. The equivalence reads the native coordinates. -/
@[no_expose] def primePowerTupleIdealIso (k r : ℕ) : D[p,n,k,r] ≅ Q[p,n,k,r] where
  hom := Pi.lift (toIdeal hm hz hp hn k r)
  inv := fromIdeal hm hz hp hn k r
  hom_inv_id := by
    apply higherInfinitesimalsTuple.hom_ext
    intro i
    apply ConcreteCategory.ext_apply
    intro x
    change coord A[p,n] k r i (fromIdeal hm hz hp hn k r (Pi.lift (toIdeal hm hz hp hn k r) x)) = _
    rw [fromIdeal_coord, Types.pi_lift_π_apply]
    rfl
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    apply ConcreteCategory.ext_apply
    intro x
    change Pi.π F[p,n,k,r] i (Pi.lift (toIdeal hm hz hp hn k r) (fromIdeal hm hz hp hn k r x)) = _
    rw [Types.pi_lift_π_apply]
    exact Subtype.ext (fromIdeal_coord hm hz hp hn k r x i)

/-- Projecting the comparison to a factor ideal reads the original tuple coordinate. -/
theorem primePowerTupleIdealIso_hom_coord (k r : ℕ) (x : D[p,n,k,r]) (i : Fin r) :
    (Pi.π F[p,n,k,r] i ((primePowerTupleIdealIso hm hz hp hn k r).hom x)).val =
      coord A[p,n] k r i x := by
  change (Pi.π F[p,n,k,r] i (Pi.lift (toIdeal hm hz hp hn k r) x)).val = _
  rw [Types.pi_lift_π_apply]
  rfl

/-- The inverse lift uses the residue underlying each actual ideal product projection. -/
theorem primePowerTupleIdealIso_inv_coord (k r : ℕ) (x : Q[p,n,k,r]) (i : Fin r) :
    coord A[p,n] k r i ((primePowerTupleIdealIso hm hz hp hn k r).inv x) =
      (Pi.π F[p,n,k,r] i x).val := fromIdeal_coord hm hz hp hn k r x i

private theorem threshold_le {k l : ℕ} (h : k ≤ l) :
    n ⌈/⌉ (l + 1) ≤ n ⌈/⌉ (k + 1) :=
  (ceilDiv_le_iff_le_mul (Nat.succ_pos l)).2
    (((ceilDiv_le_iff_le_mul (Nat.succ_pos k)).1 le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)))

/-- The smaller order ideal includes into the larger order ideal of the same residue ring. -/
theorem primePowerTupleIdeal_le (p n : ℕ) {k l : ℕ} (h : k ≤ l) : J[p,n,k] ≤ J[p,n,l] :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (threshold_le h))

/-- Native tuple order inclusions become the product of literal ideal inclusions. -/
theorem primePowerTupleIdealIso_orderInclusion (r : ℕ) {k l : ℕ} (h : k ≤ l) :
    orderInclusion A[p,n] r h ≫ (primePowerTupleIdealIso hm hz hp hn l r).hom =
      (primePowerTupleIdealIso hm hz hp hn k r).hom ≫
        Limits.Pi.map (f := F[p,n,k,r]) (g := F[p,n,l,r])
          (fun _ ↦ ↾Submodule.inclusion (primePowerTupleIdeal_le p n h)) := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, Limits.Pi.map_π]
  apply ConcreteCategory.ext_apply
  intro x
  apply Subtype.ext
  change (Pi.π F[p,n,l,r] i ((primePowerTupleIdealIso hm hz hp hn l r).hom
    (orderInclusion A[p,n] r h x))).val =
      (Pi.π F[p,n,k,r] i ((primePowerTupleIdealIso hm hz hp hn k r).hom x)).val
  rw [primePowerTupleIdealIso_hom_coord, primePowerTupleIdealIso_hom_coord]
  exact ConcreteCategory.congr_hom (orderInclusion_coord A[p,n] r h i) x

private theorem tuple_ext (k r : ℕ) (x y : D[p,n,k,r])
    (he : ∀ i, coord A[p,n] k r i x = coord A[p,n] k r i y) : x = y := by
  let f : PUnit ⟶ D[p,n,k,r] := ↾fun _ ↦ x
  let g : PUnit ⟶ D[p,n,k,r] := ↾fun _ ↦ y
  have hfg : f = g := higherInfinitesimalsTuple.hom_ext A[p,n] k r (fun i ↦
    ConcreteCategory.ext_apply fun _ ↦ he i)
  exact ConcreteCategory.congr_hom hfg PUnit.unit

include hm hz hp hn in
/-- The image of the actual tuple order inclusion consists of the points whose coordinates
all belong to the source ideal. -/
theorem mem_range_orderInclusion_primePower_iff (r : ℕ) {k l : ℕ} (h : k ≤ l)
    (x : D[p,n,l,r]) : x ∈ Set.range (orderInclusion A[p,n] r h) ↔
      ∀ i, coord A[p,n] l r i x ∈ J[p,n,k] := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact (ConcreteCategory.congr_hom (orderInclusion_coord A[p,n] r h i) y).symm ▸
      coord_ideal hm hz hp hn k r y i
  · intro hx
    let q : PUnit ⟶ Q[p,n,k,r] := Pi.lift (fun i ↦ ↾fun _ ↦ ⟨coord A[p,n] l r i x, hx i⟩)
    let y := (primePowerTupleIdealIso hm hz hp hn k r).inv (q PUnit.unit)
    refine ⟨y, tuple_ext l r _ _ (fun i ↦ ?_)⟩
    have hi := ConcreteCategory.congr_hom (orderInclusion_coord A[p,n] r h i) y
    change coord A[p,n] l r i (orderInclusion A[p,n] r h y) = coord A[p,n] k r i y at hi
    rw [hi, primePowerTupleIdealIso_inv_coord]
    change (Pi.π F[p,n,k,r] i (q PUnit.unit)).val = _
    unfold q
    rw [Types.pi_lift_π_apply]
    rfl

include hm hz hp hn in
/-- With no coordinates the tuple order map is always invertible. Otherwise it is invertible
exactly when the corresponding scalar thresholds agree. -/
theorem isIso_orderInclusion_primePower_iff (r : ℕ) {k l : ℕ} (h : k ≤ l) :
    IsIso (orderInclusion A[p,n] r h) ↔ r = 0 ∨ n ⌈/⌉ (k + 1) = n ⌈/⌉ (l + 1) := by
  rw [isIso_iff_bijective]
  constructor
  · intro hb
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    have hs : Function.Surjective (higherInfinitesimals.orderInclusion A[p,n] h) := by
      intro x
      let a := higherInfinitesimals.ι A[p,n] l x
      have ha : a ∈ J[p,n,l] := Ideal.mem_span_singleton.mpr
        ((higherInfinitesimals.mem_range_ι_zmod_primePow_iff hm hz hp hn l a).mp ⟨x, rfl⟩)
      let q : PUnit ⟶ Q[p,n,l,r] := Pi.lift (fun _ ↦ ↾fun _ ↦ ⟨a, ha⟩)
      let z := (primePowerTupleIdealIso hm hz hp hn l r).inv (q PUnit.unit)
      let i : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
      have hz' := (mem_range_orderInclusion_primePower_iff hm hz hp hn r h z).mp (hb.2 z) i
      rw [primePowerTupleIdealIso_inv_coord] at hz'
      change (Pi.π F[p,n,l,r] i (q PUnit.unit)).val ∈ J[p,n,k] at hz'
      unfold q at hz'
      rw [Types.pi_lift_π_apply] at hz'
      exact (higherInfinitesimals.mem_range_orderInclusion_zmod_primePow_iff hm hz hp hn h x).mpr
        (Ideal.mem_span_singleton.mp hz')
    have hi : IsIso (higherInfinitesimals.orderInclusion A[p,n] h) :=
      (isIso_iff_bijective _).mpr ⟨(mono_iff_injective _).mp inferInstance, hs⟩
    exact (higherInfinitesimals.isIso_orderInclusion_zmod_primePow_iff hm hz hp hn h).mp hi
  · intro he
    refine ⟨(mono_iff_injective _).mp inferInstance, fun x ↦
      (mem_range_orderInclusion_primePower_iff hm hz hp hn r h x).mpr (fun i ↦ ?_)⟩
    rcases he with hr | ht
    · exact (ne_of_gt (Nat.zero_lt_of_lt i.isLt) hr).elim
    · change coord A[p,n] l r i x ∈
        Ideal.span { (p : A[p,n]) ^ (n ⌈/⌉ (k + 1)) }
      rw [ht]
      exact coord_ideal hm hz hp hn l r x i

end CategoryTheory.higherInfinitesimalsTuple
