/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # Parity-separated normal-subgroup divisor sums for dihedral groups -/

namespace MetaMathlibExt
open DihedralGroup Finset Nat
private def rot {n : ℕ} (A : AddSubgroup (ZMod n)) : Subgroup (DihedralGroup n)
    where
  carrier :=
    {g |
      match g with
      | r i => i ∈ A
      | sr _ => False}
  one_mem' := A.zero_mem
  mul_mem' := by
    rintro (a | a) (b | b) ha hb <;>
      first
      | contradiction
      | exact A.add_mem ha hb
  inv_mem' := by
    rintro (a | a) ha <;>
      first
      | contradiction
      | exact A.neg_mem ha

private lemma normalRot {n : ℕ} (A : AddSubgroup (ZMod n)) : (rot A).Normal := by
  constructor;
  rintro (b | b) B (g | g) <;>
    first
    | contradiction
    |
      (simp only [r_mul_r, sr_mul_r, sr_mul_sr, inv_r, inv_sr]; change _ ∈ A;
        first
        | simpa [add_comm, add_left_comm, add_assoc] using B
        | simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using A.neg_mem B)

private lemma sizeRot {n : ℕ} (A : AddSubgroup (ZMod n)) : Nat.card (rot A) = Nat.card A := by
  let f : A → rot A := fun x ↦ ⟨r x.val, x.property⟩
  have B : Function.Bijective f :=
    ⟨fun a b H ↦ Subtype.ext (DihedralGroup.r.inj (congrArg Subtype.val H)), by
      rintro ⟨a | a, H⟩
      · exact ⟨⟨a, H⟩, rfl⟩
      · exact H.elim⟩
  exact Nat.card_congr (Equiv.ofBijective f B).symm

private def rotPart {n : ℕ} (H : Subgroup (DihedralGroup n)) : AddSubgroup (ZMod n)
    where
  carrier := {x | r x ∈ H}
  zero_mem' := by change r 0 ∈ H; rw [r_zero]; exact H.one_mem
  add_mem' := fun a b ↦ H.mul_mem a b
  neg_mem' := fun a ↦ H.inv_mem a

private lemma normalTwo {n : ℕ} (H : Subgroup (DihedralGroup n)) (hH : H.Normal) {j : ZMod n}
    (J : sr j ∈ H) : (2 : ZMod n) ∈ rotPart H := by
  have K := hH.conj_mem (sr j) J (r (-1)); have V := H.mul_mem J K
  simp only [r_mul_sr, sr_mul_r, sr_mul_sr, inv_r] at V
  change r 2 ∈ H; convert V using 2; ring

private def charTwo {n : ℕ} (even : 2 ∣ n) (e : ZMod 2) :
    DihedralGroup n →* Multiplicative (ZMod 2)
    where
  toFun := fun g ↦
    Multiplicative.ofAdd
      (match g with
      | r i => ZMod.castHom even (ZMod 2) i
      | sr i => ZMod.castHom even (ZMod 2) i + e)
  map_one' := by
    change Multiplicative.ofAdd (ZMod.castHom even (ZMod 2) 0) = 1;
    rw [map_zero]; rfl
  map_mul' := by
    let π := ZMod.castHom even (ZMod 2)
    rintro (i | i) (j | j)
    · change π (i + j) = π i + π j; exact map_add π i j
    · change π (j - i) + e = π i + (π j + e); rw [map_sub];
      exact (by decide : ∀ a b e : ZMod 2, b - a + e = a + (b + e)) _ _ _
    · change π (i + j) + e = (π i + e) + π j; rw [map_add]; abel
    · change π (j - i) = (π i + e) + (π j + e); rw [map_sub];
      exact (by decide : ∀ a b e : ZMod 2, b - a = (a + e) + (b + e)) _ _ _

private lemma chiKer {n : ℕ} (h : 2 ∣ n) (e : ZMod 2) (i : ZMod n) :
    (r i ∈ (charTwo h e).ker ↔ ZMod.castHom h (ZMod 2) i = 0) ∧
      (sr i ∈ (charTwo h e).ker ↔ ZMod.castHom h (ZMod 2) i = e) :=
  by
  refine ⟨Iff.rfl, ?_⟩;
  change ZMod.castHom h (ZMod 2) i + e = 0 ↔ ZMod.castHom h (ZMod 2) i = e;
  generalize ZMod.castHom h (ZMod 2) i = a; revert a e; decide

private lemma sizeKer {n : ℕ} [NeZero n] (h : 2 ∣ n) (e : ZMod 2) :
    Nat.card (charTwo h e).ker = n := by
  let f := charTwo h e;
  have sur : Function.Surjective f := by
    intro u;
    obtain ⟨a, A⟩ := ZMod.castHom_surjective h u.toAdd;
    exact ⟨r a, congrArg Multiplicative.ofAdd A⟩
  have idx : f.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr sur, Subgroup.card_top];
    exact Nat.card_congr Multiplicative.toAdd |>.trans (Nat.card_zmod _)
  have D := f.ker.index_mul_card;
  change f.ker.index * Nat.card f.ker = Nat.card (DihedralGroup n) at D;
  rw [idx, DihedralGroup.nat_card] at D; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) D

private lemma classify {n : ℕ} [NeZero n] (H : Subgroup (DihedralGroup n))
    (normal : H.Normal) :
    (∃ A, H = rot A) ∨ H = ⊤ ∨ ∃ (h : 2 ∣ n) (e : ZMod 2), H = (charTwo h e).ker := by
  classical
  let A := rotPart H; by_cases ref : ∃ j, sr j ∈ H
  swap
  · left; use A; ext (i | i)
    · rfl
    · exact ⟨fun v ↦ ref ⟨i, v⟩, False.elim⟩
  obtain ⟨j, J⟩ := ref; have two := normalTwo H normal J
  have refmem (i : ZMod n) : sr i ∈ H ↔ i - j ∈ A := by
    constructor
    · intro u; exact H.mul_mem J u
    · intro u; have E := H.mul_mem J u; simpa only [sr_mul_r, add_sub_cancel] using E
  by_cases one : (1 : ZMod n) ∈ A
  · right; left; apply top_unique; intro g _;
    have all (i : ZMod n) : i ∈ A := by
      have E := A.nsmul_mem one i.val;
      simpa [nsmul_eq_mul] using E
    rcases g with i | i
    · exact all i
    · exact (refmem i).mpr (all _)
  have parity (k : ℕ) : (k : ZMod n) ∈ A ↔ 2 ∣ k := by
    obtain ⟨b, B⟩ : ∃ b, k = 2 * b + k % 2 := ⟨k / 2, (Nat.div_add_mod ..).symm⟩
    have even : ((2 * b : ℕ) : ZMod n) ∈ A := by
      simpa [nsmul_eq_mul, mul_comm] using A.nsmul_mem two b
    have E : (k : ZMod n) = ((2 * b : ℕ) : ZMod n) + ((k % 2 : ℕ) : ZMod n) := by
      rw [← Nat.cast_add, B.symm]
    rw [E, A.add_mem_cancel_left even];
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h] <;> simp_all
  have h : 2 ∣ n := (parity n).mp (by simp)
  have ker (i : ZMod n) : i ∈ A ↔ ZMod.castHom h (ZMod 2) i = 0 := by
    have V := parity i.val;
    rw [ZMod.natCast_zmod_val] at V;
    exact
      V.trans
        ((ZMod.natCast_eq_zero_iff ..).symm.trans
          (by rw [ZMod.castHom_apply, ZMod.cast_eq_val]))
  right; right; refine ⟨h, ZMod.castHom h (ZMod 2) j, ?_⟩; ext (i | i)
  · exact (ker i).trans (chiKer h _ i).1.symm
  · rw [refmem, ker, map_sub, sub_eq_zero, (chiKer h _ i).2]

open Classical in
private noncomputable def rots (n : ℕ) [NeZero n] :=
  (Finset.univ : Finset (AddSubgroup (ZMod n))).image rot

private lemma rotSum (n : ℕ) [NeZero n] : ∑ H ∈ rots n, Nat.card H = ∑ d ∈ n.divisors, d := by
  classical
  have inju : Function.Injective (rot (n := n)) := fun A B h ↦ by
    ext x;
    exact SetLike.ext_iff.mp h (r x)
  rw [rots, Finset.sum_image (fun _ _ _ _ ↦ @inju _ _)]
  simp only [sizeRot]; symm; rw [← Finset.sum_attach]
  let f (A : AddSubgroup (ZMod n)) : n.divisors :=
    ⟨Nat.card A,
      Nat.mem_divisors.mpr ⟨by simpa using A.card_addSubgroup_dvd_card, NeZero.ne n⟩⟩
  have onto : Function.Surjective f := by
    intro d;
    have D := (Nat.mem_divisors.mp d.property).1;
    use AddSubgroup.zmultiples ((n / d.val : ℕ) : ZMod n); apply Subtype.ext;
    change Nat.card _ = _;
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne n),
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd D), Nat.div_div_self D (NeZero.ne n)]
  let e :=
    Equiv.ofBijective f
      ⟨fun A B h ↦ IsAddCyclic.addSubgroup_eq_iff_card_eq.mpr (congrArg Subtype.val h), onto⟩
  exact (Fintype.sum_equiv e (fun A ↦ Nat.card A) (fun d ↦ d.val) (fun _ ↦ rfl)).symm

open Classical in
private noncomputable def normals (n : ℕ) [NeZero n] :=
  Finset.univ.filter (fun H : Subgroup (DihedralGroup n) ↦ H.Normal)

private lemma mass (n : ℕ) [NeZero n] :
    (∑ H ∈ normals n, Nat.card H) =
      (∑ d ∈ n.divisors, d) + (if 2 ∣ n then 4 * n else 2 * n) := by
  classical
  have topn : (⊤ : Subgroup (DihedralGroup n)) ∉ rots n := by
    intro h;
    obtain ⟨A, _, E⟩ := Finset.mem_image.mp h;
    exact (show sr (0 : ZMod n) ∉ rot A from id) (E ▸ Subgroup.mem_top _)
  have mem (H : Subgroup (DihedralGroup n)) : H ∈ rots n ↔ ∃ A, H = rot A := by
    simp [rots, eq_comm]
  have nr (H : Subgroup (DihedralGroup n)) : H ∈ normals n ↔ H.Normal := by simp [normals]
  by_cases h : 2 ∣ n
  · let k (e : ZMod 2) := (charTwo h e).ker
    have out (e : ZMod 2) : k e ∉ rots n := by
      rintro H; obtain ⟨A, E⟩ := (mem _).mp H;
      obtain ⟨a, A'⟩ := ZMod.castHom_surjective h e; have S := (chiKer h e a).2.mpr A';
      change sr a ∈ k e at S; rw [E] at S; exact S
    have nt (e : ZMod 2) : k e ≠ ⊤ := by
      intro H; have C := sizeKer h e;
      change Nat.card (k e) = n at C; rw [H, Subgroup.card_top, DihedralGroup.nat_card] at C;
      have N := NeZero.ne n; omega
    have ne : k 0 ≠ k 1 := by
      intro e;
      have H : sr (0 : ZMod n) ∈ k 0 := (chiKer h 0 0).2.mpr (map_zero _); rw [e] at H;
      have V := (chiKer h 1 0).2.mp H; simp at V
    have full : normals n = insert (k 0) (insert (k 1) (insert ⊤ (rots n))) := by
      ext H; rw [nr]; simp only [mem_insert, mem]; constructor
      · intro N; rcases classify H N with A | T | ⟨h', e, E⟩
        · tauto
        · tauto
        · have v := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) e;
          rcases v with rfl | rfl <;> tauto
      · rintro (rfl | rfl | rfl | ⟨A, rfl⟩);
        exacts [MonoidHom.normal_ker _, MonoidHom.normal_ker _, inferInstance, normalRot A]
    rw [ite_eq_left h, full, Finset.sum_insert (by simp [ne, nt, out]),
      Finset.sum_insert (by simp [nt, out]), Finset.sum_insert topn, rotSum,
      Subgroup.card_top, DihedralGroup.nat_card, sizeKer, sizeKer];
    omega
  · have full : normals n = insert ⊤ (rots n) := by
      ext H; rw [nr, mem_insert, mem]; constructor
      · intro a; rcases classify H a with R | T | ⟨h', _⟩ <;> tauto
      · rintro (rfl | ⟨A, rfl⟩); exacts [inferInstance, normalRot A]
    rw [ite_eq_right h, full, Finset.sum_insert topn, rotSum, Subgroup.card_top,
      DihedralGroup.nat_card];
    omega

private abbrev sig (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (d : ℝ)

private abbrev ok (u : Bool) (n : ℕ) : Prop :=
  u = false ∨ n % 2 = 1

private lemma hyper (X : ℕ) (u : Bool) :
    (∑ n ∈ Icc 1 X, if ok u n then sig n else 0) =
      ∑ a ∈ Icc 1 X,
        if ok u a then ∑ b ∈ Icc 1 (X / a), if ok u b then (b : ℝ) else 0 else 0 := by
  classical
  let A := Icc 1 X; let w (d b : ℕ) : ℝ := if ok u (d * b) then b else 0
  have E (n : ℕ) (N : n ∈ A) :
    (if ok u n then sig n else 0) = ∑ d ∈ A, if d ∣ n then w d (n / d) else 0 := by
    have bounds := mem_Icc.mp N; have hn : n ≠ 0 := by omega
    have eq : A.filter (· ∣ n) = n.divisors := by
      ext d; rw [mem_filter, Nat.mem_divisors]; constructor
      · tauto
      · rintro ⟨D, _⟩;
        exact
          ⟨mem_Icc.mpr
              ⟨Nat.pos_of_dvd_of_pos D bounds.1, (Nat.le_of_dvd bounds.1 D).trans bounds.2⟩,
            D⟩
    rw [← Finset.sum_filter, eq];
    have f : ∀ d ∈ n.divisors, w d (n / d) = if ok u n then ((n / d : ℕ) : ℝ) else 0 :=
      fun d D ↦ by dsimp [w]; rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp D).1]
    rw [sum_congr rfl f, sum_ite_irrel]; split_ifs
    · exact (Nat.sum_div_divisors n (fun j ↦ (j : ℝ))).symm
    · simp
  rw [sum_congr rfl E, sum_comm]; apply sum_congr rfl; intro d D; have bd := mem_Icc.mp D
  rw [← sum_filter];
  have eq : (∑ n ∈ A.filter (d ∣ ·), w d (n / d)) = ∑ j ∈ Icc 1 (X / d), w d j := by
    apply sum_bij' (fun n _ ↦ n / d) (fun j _ ↦ d * j)
    · intro n h; obtain ⟨N, v⟩ := mem_filter.mp h; have nb := mem_Icc.mp N;
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd nb.1 v) bd.1, Nat.div_le_div_right nb.2⟩
    · intro j h; have J := mem_Icc.mp h;
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos bd.1 J.1, ?_⟩, dvd_mul_right ..⟩;
      exact (mul_comm d j) ▸ (Nat.le_div_iff_mul_le bd.1).mp J.2
    · intro n h; exact Nat.mul_div_cancel' (mem_filter.mp h).2
    · intro j _; exact Nat.mul_div_cancel_left j bd.1
    · intro n _; rfl
  rw [eq]; by_cases h : ok u d
  · rw [ite_eq_left h]; apply sum_congr rfl; intro b _; dsimp [w]; congr 1;
    cases u <;> simp_all [ok, Nat.mul_mod]
  · rw [ite_eq_right h]; apply sum_eq_zero; intro b _; dsimp [w]; apply ite_eq_right;
    cases u <;> simp_all [ok, Nat.mul_mod]

private lemma linearSum (X : ℕ) (u : Bool) :
    (∑ j ∈ Icc 1 X, if ok u j then (j : ℝ) else 0) =
      if u then (((X + 1) / 2 : ℕ) : ℝ) ^ 2 else (X : ℝ) * (X + 1) / 2 := by
  cases u
  · simp only [ok, true_or, ite_true, Bool.false_eq_true, ite_false];
    induction X with
    | zero => simp
    | succ X ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
  · simp only [Bool.true_eq_false, false_or, ok, ite_true];
    induction X with
    | zero => simp
    | succ X ih =>
      rw [sum_Icc_succ_top (by omega), ih]; by_cases h : (X + 1) % 2 = 1
      · rw [ite_eq_left h, show (X + 1 + 1) / 2 = (X + 1) / 2 + 1 by omega]; push_cast;
        have HK : X + 1 = 2 * ((X + 1) / 2) + 1 := by omega
        have H : (X : ℝ) + 1 = 2 * (((X + 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast HK
        linear_combination H
      · rw [ite_eq_right h, add_zero, show (X + 1 + 1) / 2 = (X + 1) / 2 by omega]

private noncomputable abbrev zterm (u : Bool) (d : ℕ) : ℝ :=
  if ok u d then 1 / (d : ℝ) ^ 2 else 0

private noncomputable abbrev zlim (u : Bool) : ℝ :=
  if u then Real.pi ^ 2 / 8 else Real.pi ^ 2 / 6

private lemma baseline (u : Bool) : HasSum (zterm u) (zlim u) := by
  let f (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2;
  have hf : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  cases u
  · change HasSum (fun n ↦ if ok false n then f n else 0) (Real.pi ^ 2 / 6);
    simpa [ok] using hf
  · have S : Summable (zterm true) :=
      Summable.of_nonneg_of_le (fun n ↦ by dsimp [zterm]; split_ifs <;> positivity)
        (fun n ↦ by
          dsimp [zterm, f];
          split_ifs <;>
            first
            | exact le_rfl
            | positivity)
        hf.summable
    let even (n : ℕ) := f (2 * n); let odd (n : ℕ) := f (2 * n + 1)
    have ev : HasSum even ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6)) := by
      convert hf.mul_left (1 / 4) using 1; funext n; dsimp [even, f]; push_cast; ring
    have od : Summable odd :=
      hf.summable.comp_injective (i := fun n : ℕ ↦ 2 * n + 1)
        (by intro a b e; change 2 * a + 1 = 2 * b + 1 at e; omega)
    have E := tsum_even_add_odd (f := f) ev.summable od
    have Z : (fun n ↦ zterm true (2 * n)) = (fun _ : ℕ ↦ (0 : ℝ)) := by
      funext n;
      simp [zterm, ok]
    have O : (fun n ↦ zterm true (2 * n + 1)) = odd := by funext n; simp [zterm, ok, odd, f]
    have T := tsum_even_add_odd (f := zterm true) (Z ▸ summable_zero) (O ▸ od);
    rw [Z, O, tsum_zero, zero_add] at T
    have V : (∑' n, odd n) = Real.pi ^ 2 / 8 := by
      change (∑' n, even n) + (∑' n, odd n) = _ at E; rw [ev.tsum_eq, hf.tsum_eq] at E;
      linarith
    change HasSum _ (Real.pi ^ 2 / 8); rw [← V, T]; exact S.hasSum

private lemma tailBound (X : ℕ) (X0 : 0 < X) (u : Bool) :
    |(∑ d ∈ Icc 1 X, zterm u d) - zlim u| ≤ 1 / (X : ℝ) := by
  have V := baseline u; let f := zterm u
  have zero : f 0 = 0 := by simp [f, zterm]
  have shift : ∑ d ∈ Icc 1 X, f d = ∑ d ∈ range (X + 1), f d := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]; simp [zero]
  rw [shift]; let g (n : ℕ) := f (n + (X + 1));
  have G : Summable g := (summable_nat_add_iff _).mpr V.summable
  have sum : (∑ d ∈ range (X + 1), f d) + (∑' n, g n) = zlim u :=
    (V.summable.sum_add_tsum_nat_add (X + 1)).trans V.tsum_eq
  have pos (n : ℕ) : 0 ≤ g n := by dsimp [g, f, zterm]; split_ifs <;> positivity
  rw [show (∑ d ∈ range (X + 1), f d) - zlim u = -(∑' n, g n) by linarith, abs_neg,
    abs_of_nonneg (tsum_nonneg pos)]
  have est (n : ℕ) : (∑ i ∈ range n, g i) ≤ 1 / (X : ℝ) - 1 / (X + n : ℕ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]; let y : ℝ := X + n; have y0 : 0 < y := by dsimp [y]; positivity
      have up : g n ≤ 1 / (y + 1) ^ 2 := by
        dsimp [g, f, zterm, y]; push_cast; split_ifs
        · exact le_of_eq (by ring)
        · positivity
      have inv : 1 / (y + 1) ^ 2 ≤ 1 / y - 1 / (y + 1) := by field_simp; nlinarith
      push_cast at ih ⊢; change _ ≤ 1 / (X : ℝ) - 1 / y at ih;
      have eq : (X : ℝ) + (n + 1) = y + 1 := by dsimp [y]; ring
      rw [eq]; linarith
  exact
    le_of_tendsto' G.tendsto_sum_tsum_nat
      (fun n ↦ le_trans (est n) (sub_le_self _ (by positivity)))

private noncomputable abbrev weight (u : Bool) : ℝ :=
  if u then 1 / 4 else 1 / 2

private abbrev linearPart (u : Bool) (x : ℕ) : ℝ :=
  ∑ b ∈ Icc 1 x, if ok u b then (b : ℝ) else 0

private lemma localBound (u : Bool) (X d : ℕ) (D : d ∈ Icc 1 X) :
    |linearPart u (X / d) - weight u * ((X : ℝ) / d) ^ 2| ≤ 3 * ((X : ℝ) / d) := by
  let y : ℝ := (X : ℝ) / d; let m := X / d; have dp := (mem_Icc.mp D).1;
  have pos : 0 < (d : ℝ) := by exact_mod_cast dp
  have lo : (m : ℝ) ≤ y := Nat.cast_div_le
  have hi : y < (m : ℝ) + 1 :=
    (div_lt_iff₀ pos).mpr
      (by
        have B := Nat.lt_mul_div_succ X dp;
        exact_mod_cast (show X < (m + 1) * d by simpa [mul_comm] using B))
  have yp : 1 ≤ y :=
    (le_div_iff₀ pos).mpr
      (by simpa using (show (d : ℝ) ≤ X by exact_mod_cast (mem_Icc.mp D).2))
  change |linearPart u m - weight u * y ^ 2| ≤ 3 * y; rw [linearPart, linearSum];
  cases u <;> simp only [weight, Bool.false_eq_true, ite_false, ite_true] <;> apply abs_le.mpr
  · constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr lo) (by positivity : 0 ≤ y + (m : ℝ)),
        mul_nonneg (show 0 ≤ (m : ℝ) + 1 - y by linarith)
          (show 0 ≤ y + (m : ℝ) by positivity)]
  · let q := (m + 1) / 2;
    have L : 2 * (q : ℝ) ≤ m + 1 := by exact_mod_cast (show 2 * q ≤ m + 1 by dsimp [q]; omega)
    have R : (m : ℝ) ≤ 2 * q := by exact_mod_cast (show m ≤ 2 * q by dsimp [q]; omega)
    change -(3 * y) ≤ (q : ℝ) ^ 2 - 1 / 4 * y ^ 2 ∧ (q : ℝ) ^ 2 - 1 / 4 * y ^ 2 ≤ 3 * y
    constructor <;>
      nlinarith [mul_nonneg (show 0 ≤ y + 1 - 2 * q by linarith)
          (show 0 ≤ y + 2 * q by positivity),
        mul_nonneg (show 0 ≤ 2 * q + 1 - y by linarith) (show 0 ≤ y + 2 * q by positivity)]

private lemma sigmaBound (X : ℕ) (X0 : 0 < X) (u : Bool) :
    |(∑ n ∈ Icc 1 X, if ok u n then sig n else 0) - weight u * zlim u * X ^ 2| ≤
      4 * X * (1 + Real.log X) := by
  let S := Icc 1 X; let c := weight u * (X : ℝ) ^ 2
  have pos : 0 ≤ c := by dsimp [c, weight]; split_ifs <;> positivity
  have W : weight u ≤ 1 := by cases u <;> norm_num [weight]
  have approx :
    |(∑ a ∈ S, if ok u a then linearPart u (X / a) else 0) - c * (∑ a ∈ S, zterm u a)| ≤
      3 * X * (harmonic X : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]; apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ a ∈ S, (3 * X : ℝ) * (a : ℝ)⁻¹ := by
        apply sum_le_sum; intro a ha; dsimp only [zterm]; by_cases h : ok u a
        · simp only [h, ite_true];
          convert localBound u X a ha using 1 <;> (try dsimp only [c]) <;> ring
        · simp only [h, ite_false, mul_zero, sub_self, abs_zero]; positivity
      _ = _ := by rw [← mul_sum, harmonic_eq_sum_Icc]; push_cast; rfl
  have err : |c * (∑ a ∈ S, zterm u a) - c * zlim u| ≤ (X : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg pos];
    apply (mul_le_mul_of_nonneg_left (tailBound X X0 u) pos).trans
    have z : (X : ℝ) ≠ 0 := by exact_mod_cast X0.ne'
    dsimp [c]; field_simp; nlinarith [mul_nonneg (sub_nonneg.mpr W) (sq_nonneg (X : ℝ))]
  rw [hyper]; change |(∑ a ∈ S, if ok u a then linearPart u (X / a) else 0) - _| ≤ _;
  rw [show weight u * zlim u * (X : ℝ) ^ 2 = c * zlim u by dsimp [c]; ring]
  have tri :=
    abs_sub_le (∑ a ∈ S, if ok u a then linearPart u (X / a) else 0)
      (c * (∑ a ∈ S, zterm u a)) (c * zlim u)
  have H := harmonic_le_one_add_log X;
  have poslog := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast X0)
  nlinarith [mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (3 : ℝ) * X),
    mul_nonneg (show (0 : ℝ) ≤ X by positivity) poslog]

open Filter Asymptotics
private lemma finishMass (A : ℕ → ℝ)
    (hA : ∀ n > 0, A n = sig n + if 2 ∣ n then 4 * (n : ℝ) else 2 * n) :
    let B (u : Bool) (X : ℕ) := ∑ n ∈ Icc 1 X, if decide (n % 2 = 1) = u then A n else 0
    let g (X : ℕ) := (X : ℝ) * Real.log (2 * X)
    (fun X ↦ B true X - (Real.pi ^ 2 / 32 + 1 / 2) * X ^ 2) =O[atTop] g ∧
      (fun X ↦ B false X - (5 * Real.pi ^ 2 / 96 + 1) * X ^ 2) =O[atTop] g := by
  intro B g
  have estimates (X : ℕ) (hX : 1 ≤ X) :
    |B true X - (Real.pi ^ 2 / 32 + 1 / 2) * X ^ 2| ≤ 36 * X * (1 + Real.log X) ∧
      |B false X - (5 * Real.pi ^ 2 / 96 + 1) * X ^ 2| ≤ 36 * X * (1 + Real.log X) := by
    let S := Icc 1 X; let odds := ∑ n ∈ S, if ok true n then sig n else 0;
    let allS := ∑ n ∈ S, sig n
    let o := linearPart true X; let a := linearPart false X
    have O := sigmaBound X hX true;
    change |odds - (1 / 4) * (Real.pi ^ 2 / 8) * X ^ 2| ≤ _ at O
    have F := sigmaBound X hX false;
    change
      |(∑ n ∈ S, if ok false n then sig n else 0) - (1 / 2) * (Real.pi ^ 2 / 6) * X ^ 2| ≤
        _ at F;
    simp only [ok, true_or, ite_true] at F
    have B1 : B true X = odds + 2 * o := by
      dsimp only [B, odds, o, linearPart]; rw [mul_sum, ← sum_add_distrib];
      apply sum_congr rfl; intro n hn; rw [hA n (mem_Icc.mp hn).1]; by_cases e : n % 2 = 1
      · have f : ¬2 ∣ n := by omega
        simp [ok, e, f]
      · simp [ok, e]
    have B2 : B false X = allS - odds + 4 * (a - o) := by
      dsimp only [B, allS, odds, a, o, linearPart];
      rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib];
      apply sum_congr rfl; intro n hn; rw [hA n (mem_Icc.mp hn).1]; by_cases e : n % 2 = 1
      · simp [ok, e]
      · have f : 2 ∣ n := by omega
        simp [ok, e, f]
    have lo := localBound true X 1 (mem_Icc.mpr ⟨le_rfl, hX⟩);
    have la := localBound false X 1 (mem_Icc.mpr ⟨le_rfl, hX⟩)
    simp only [Nat.div_one, Nat.cast_one, div_one, weight, ite_true, Bool.false_eq_true,
      ite_false] at lo la
    change |o - 1 / 4 * (X : ℝ) ^ 2| ≤ 3 * (X : ℝ) at lo;
    change |a - 1 / 2 * (X : ℝ) ^ 2| ≤ 3 * (X : ℝ) at la
    rw [abs_le] at F O lo la; rw [B1, B2, abs_le, abs_le];
    have H :=
      mul_nonneg (show 0 ≤ (X : ℝ) by positivity)
        (Real.log_nonneg (show 1 ≤ (X : ℝ) by exact_mod_cast hX))
    change -(4 * X * (1 + Real.log X)) ≤ allS - 1 / 2 * (Real.pi ^ 2 / 6) * X ^ 2 ∧ _ at F;
    constructor <;> constructor <;> nlinarith [F.1, F.2, O.1, O.2, lo.1, lo.2, la.1, la.2]
  have hlog (X : ℕ) (H : 3 ≤ X) : 36 * (X : ℝ) * (1 + Real.log X) ≤ 108 * ‖g X‖ := by
    have L : 1 / 2 ≤ Real.log (2 : ℝ) := by
      have b := Real.one_sub_inv_le_log_of_pos (show 0 < (2 : ℝ) by norm_num);
      norm_num at b ⊢; linarith
    have N : 0 ≤ Real.log (X : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega));
    have X0 : (X : ℝ) ≠ 0 := by positivity
    dsimp [g]; rw [Real.log_mul (by norm_num) X0, abs_of_nonneg (by positivity)];
    nlinarith [mul_nonneg (show 0 ≤ (X : ℝ) by positivity) N,
      mul_le_mul_of_nonneg_left L (show 0 ≤ (X : ℝ) by positivity)]
  constructor <;> apply Asymptotics.IsBigO.of_bound 108 <;>
      filter_upwards [eventually_ge_atTop 3] with X H <;>
    rw [Real.norm_eq_abs]
  · exact ((estimates X (by omega)).1).trans (hlog X H)
  · exact ((estimates X (by omega)).2).trans (hlog X H)

open Classical in
/-- **Parity-separated normal-subgroup divisor sums of dihedral groups.**
Let $A(n)$ be the sum of the orders of the normal subgroups of the dihedral group of order
$2n$. The rotation subgroups contribute the sum of the divisors of $n$. The whole group adds
$2n$; when $n$ is even, two further subgroups of index two each contribute $n$. Summing for
odd positive $n≤X$ gives main term $(π²/32+1/2)X²$; summing for even positive $n≤X$ gives
$(5π²/96+1)X²$. Both remainders are $O(X\log(2X))$.

Source: K. Conrad, [*Dihedral Groups II*](https://kconrad.math.uconn.edu/blurbs/grouptheory/dihedral2.pdf),
Theorem 3.8, Examples 3.9–3.12 and Remark 3.13, pp. 9–10. The parity-separated asymptotics
are derived here. -/
public theorem parity_separated_normal_subgroup_divisor_sums_of_dihedral_groups :
    let A (n : ℕ) : ℕ :=
      if h : n = 0 then 0
      else
        haveI : NeZero n := ⟨h⟩
        ∑ H : Subgroup (DihedralGroup n) with H.Normal, Nat.card H
    let B (u : Bool) (X : ℕ) :=
      ∑ n ∈ Finset.Icc 1 X, if decide (n % 2 = 1) = u then (A n : ℝ) else 0
    let g (X : ℕ) := (X : ℝ) * Real.log (2 * X)
    (∀ n > 0, A n = (∑ d ∈ n.divisors, d) + (if 2 ∣ n then 4 * n else 2 * n)) ∧
      (fun X ↦ B true X - (Real.pi ^ 2 / 32 + 1 / 2) * X ^ 2) =O[atTop] g ∧
        (fun X ↦ B false X - (5 * Real.pi ^ 2 / 96 + 1) * X ^ 2) =O[atTop] g := by
  intro A B g
  have h (n : ℕ) (N : 0 < n) :
    A n = (∑ d ∈ n.divisors, d) + (if 2 ∣ n then 4 * n else 2 * n) := by
    let nz : NeZero n := ⟨N.ne'⟩; dsimp only [A]; rw [dite_eq_right N.ne']; exact mass n
  refine ⟨h, finishMass (fun n ↦ (A n : ℝ)) ?_⟩; intro n N; rw [h n N]; push_cast;
  split_ifs <;> rfl

end MetaMathlibExt
