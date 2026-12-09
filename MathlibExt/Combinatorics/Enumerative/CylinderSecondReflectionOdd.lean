/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GridSecondReflectionTilings
import Mathlib.Algebra.Ring.Periodic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The second reflection of an odd-height cylinder

After a horizontal shift by `a`, the reflection preserves the middle row and exchanges the
remaining rows in pairs. On the middle row, the orbits are the cosets of the subgroup generated
by `a`; each needs a tile fixed by the corresponding power of the design permutation.
On a pair of rows the second iterate translates by `2 • a` and cancels the tile involution.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 31, equation (29b), pp. 20–21.
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The row-pair restriction and the grouping of shifts by order adapt `CylinderSecondReflectionEven`.
  The comparison of row representatives follows `CylinderReflectionTilings` and uses
  `reflection_shift_solutions_odd` for the unique fixed row.
-/

namespace MetaMathlibExt

namespace cylinder_r2f_odd

/-- A translate by a natural multiple of `a` does not change the column coset. -/
private theorem coset_add_nsmul {n : ℕ} (a x : ZMod n) (j : ℕ) :
    ((x + j • a : ZMod n) : ZMod n ⧸ AddSubgroup.zmultiples a) = x := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [add_comm, add_sub_cancel_right]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨j, Nat.cast_smul_eq_nsmul ℤ j a⟩

/-- On the middle row, each orbit has length `addOrderOf a` and is freely seeded by a
design fixed by that power of `σ`. -/
private noncomputable def middleRowEquiv {n : ℕ} [NeZero n] {T : Type*}
    (a : ZMod n) (σ : Equiv.Perm T) :
    {f : ZMod n → T // ∀ x, f (x + a) = σ (f x)} ≃
      ((ZMod n ⧸ AddSubgroup.zmultiples a) → {t : T // (σ ^ addOrderOf a) t = t}) := by
  let d := addOrderOf a
  let Q := ZMod n ⧸ AddSubgroup.zmultiples a
  let base (q : Q) : ZMod n := q.out
  have base_coe (q : Q) : (base q : Q) = q := Quotient.out_eq q
  have exists_offset (x : ZMod n) : ∃ j : ℕ, base (x : Q) + j • a = x := by
    have hx : x - base (x : Q) ∈ AddSubgroup.zmultiples a :=
      QuotientAddGroup.eq_iff_sub_mem.mp (base_coe (x : Q)).symm
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hd : (d : ℤ) ≠ 0 := by exact_mod_cast (addOrderOf_pos a).ne'
    refine ⟨(k % (d : ℤ)).toNat, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg (Int.emod_nonneg k hd)]
    have hmod : (k % (d : ℤ)) • a = k • a := by
      apply zsmul_eq_zsmul_iff_modEq.mpr
      exact Int.emod_emod _ _
    rw [hmod, hk, add_sub_cancel]
  let offset (x : ZMod n) := Classical.choose (exists_offset x)
  have offset_spec (x : ZMod n) : base (x : Q) + offset x • a = x :=
    Classical.choose_spec (exists_offset x)
  have iterate {f : ZMod n → T} (h : ∀ x, f (x + a) = σ (f x)) (x : ZMod n) (j : ℕ) :
      f (x + j • a) = (σ ^ j) (f x) := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ← add_assoc, h, ih, pow_succ', Equiv.Perm.mul_apply]
  have seed_residue (t : {t : T // (σ ^ d) t = t}) (j : ℕ) :
      (σ ^ j) t.val = (σ ^ (j % d)) t.val := by
    have hmul : (σ ^ (d * (j / d))) t.val = t.val := by
      rw [pow_mul, Equiv.Perm.coe_pow]
      exact (show Function.IsFixedPt (σ ^ d) t.val from t.property).iterate _
    calc
      (σ ^ j) t.val = (σ ^ (j % d + d * (j / d))) t.val := by rw [Nat.mod_add_div]
      _ = (σ ^ (j % d)) t.val := by rw [pow_add, Equiv.Perm.mul_apply, hmul]
  let extend (g : Q → {t : T // (σ ^ d) t = t}) (x : ZMod n) : T :=
    (σ ^ offset x) (g (x : Q)).val
  have extend_at (g : Q → {t : T // (σ ^ d) t = t}) (q : Q) (j : ℕ) :
      extend g (base q + j • a) = (σ ^ j) (g q).val := by
    let x := base q + j • a
    have hx : (x : Q) = q := (coset_add_nsmul a (base q) j).trans (base_coe q)
    have hoff := offset_spec x
    rw [hx] at hoff
    have hres : offset x % d = j % d :=
      nsmul_eq_nsmul_iff_modEq.mp (add_left_cancel (show _ = base q + j • a from hoff))
    change (σ ^ offset x) (g (x : Q)).val = (σ ^ j) (g q).val
    rw [hx, seed_residue (g q) (offset x), hres, ← seed_residue (g q) j]
  refine
    { toFun := fun f q => ⟨f.val (base q), ?_⟩
      invFun := fun g => ⟨extend g, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · simpa only [d, addOrderOf_nsmul_eq_zero, add_zero] using
      (iterate f.property (base q) d).symm
  · intro x
    have hstep : base (x : Q) + (offset x + 1) • a = x + a := by
      rw [succ_nsmul, ← add_assoc, offset_spec]
    rw [← hstep, extend_at, pow_succ', Equiv.Perm.mul_apply]
  · intro f
    apply Subtype.ext
    funext x
    exact (iterate f.property (base (x : Q)) (offset x)).symm.trans
      (congrArg f.val (offset_spec x))
  · intro g
    funext q
    apply Subtype.ext
    simpa only [zero_nsmul, add_zero, pow_zero, Equiv.Perm.one_apply] using extend_at g q 0

/-- Split a fixed tiling into free choices on paired rows and an equivariant middle row. -/
private noncomputable def rowsEquiv {n m : ℕ} {T : Type*} (a : ZMod n) (σ : Equiv.Perm T)
    (hσ : Function.Involutive σ) (mid : ZMod m) (p : ZMod m → Prop) [DecidablePred p]
    (fixed : ∀ y, -1 - y = y ↔ y = mid)
    (flip : ∀ y, y ≠ mid → (p (-1 - y) ↔ ¬p y)) (hmid : ¬p mid) :
    {F : ZMod n × ZMod m → T // ∀ c, F (c.1 + a, -1 - c.2) = σ (F c)} ≃
      ((Subtype p → (ZMod n ⧸ AddSubgroup.zmultiples (2 • a)) → T) ×
        {f : ZMod n → T // ∀ x, f (x + a) = σ (f x)}) := by
  let Q := ZMod n ⧸ AddSubgroup.zmultiples (2 • a)
  have mid_fix := (fixed mid).2 rfl
  have other (y : ZMod m) (h : y ≠ mid) : -1 - y ≠ mid := by
    intro hy
    apply h
    have h := congrArg (fun z : ZMod m => -1 - z) hy
    change -1 - (-1 - y) = -1 - mid at h
    rwa [sub_sub_cancel, mid_fix] at h
  have period (F : {F : ZMod n × ZMod m → T // ∀ c, F (c.1 + a, -1 - c.2) = σ (F c)})
      (y : ZMod m) : Function.Periodic (fun x => F.val (x, y)) (2 • a) := by
    intro x
    simpa only [two_nsmul, ← add_assoc, sub_sub_cancel] using
      (F.property (x + a, -1 - y)).trans ((congrArg σ (F.property (x, y))).trans (hσ _))
  have two_steps (x : ZMod n) : ((x + a + a : ZMod n) : Q) = (x : Q) := by
    rw [add_assoc, ← two_nsmul]
    simpa only [one_nsmul] using coset_add_nsmul (2 • a) x 1
  let extend (g : Subtype p → Q → T) (f : ZMod n → T) (x : ZMod n) (y : ZMod m) : T :=
    if hy : y = mid then f x
    else if hp : p y then g ⟨y, hp⟩ x
    else σ (g ⟨-1 - y, (flip y hy).2 hp⟩ (x + a : ZMod n))
  refine
    { toFun := fun F => (fun y => (period F y.val).lift,
        ⟨fun x => F.val (x, mid), fun x => by simpa only [mid_fix] using F.property (x, mid)⟩)
      invFun := fun g => ⟨fun c => extend g.1 g.2.val c.1 c.2, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨x, y⟩
    by_cases hy : y = mid
    · subst y
      simpa only [extend, mid_fix, dite_eq_left] using g.2.property x
    · by_cases hp : p y
      · simp [extend, hy, other y hy, flip y hy, hp, -QuotientAddGroup.mk_add, two_steps]
      · simpa [extend, hy, other y hy, flip y hy, hp, -QuotientAddGroup.mk_add] using (hσ _).symm
  · intro F
    apply Subtype.ext
    funext ⟨x, y⟩
    by_cases hy : y = mid
    · simp [extend, hy]
    · by_cases hp : p y
      · simp [extend, hy, hp, Function.Periodic.lift_coe]
      · simpa [extend, hy, hp, -QuotientAddGroup.mk_add, Function.Periodic.lift_coe] using
          (congrArg σ (F.property (x, y))).trans (hσ _)
  · rintro ⟨g, f⟩
    apply Prod.ext
    · funext y q
      induction q using QuotientAddGroup.induction_on with
      | _ x =>
        have hy : y.val ≠ mid := fun h => hmid (h ▸ y.property)
        simp [Function.Periodic.lift_coe, extend, hy, y.property]
    · apply Subtype.ext
      funext x
      simp [extend]

/-- A column quotient has one element per cycle of the corresponding translation. -/
private theorem card_column_mul_order {n : ℕ} [NeZero n] (a : ZMod n) :
    Fintype.card (ZMod n ⧸ AddSubgroup.zmultiples a) * addOrderOf a = n := by
  simpa only [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_zmultiples,
    ZMod.card] using (AddSubgroup.zmultiples a).index_mul_card

/-- A fixed shift contributes one free tile per paired-row orbit and one constrained seed per
middle-row orbit. -/
private theorem shiftCount {T : Type*} [Fintype T] [DecidableEq T] (n m : ℕ)
    [NeZero n] [NeZero m] (a : ZMod n) (σ : Equiv.Perm T) (hσ : Function.Involutive σ)
    (hm : Odd m) :
    fixedTilingCount (fun c => cellR2F n m (c.1 + a, c.2)) σ =
      Fintype.card T ^ ((n * m - n) / Nat.lcm (addOrderOf a) 2) *
        tileFixedCount σ (addOrderOf a) ^ (n / addOrderOf a) := by
  classical
  let mid : ZMod m := (((m + 1) / 2 : ℕ) : ZMod m) * (-1)
  let r (y : ZMod m) := -1 - y
  have fixed (y : ZMod m) : r y = y ↔ y = mid :=
    eq_comm.trans (by simpa only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_zero, r, mid]
      using Set.ext_iff.mp (reflection_shift_solutions_odd m 0 hm) y)
  have hr : Function.Involutive r := fun y => sub_sub_cancel _ _
  let p (y : ZMod m) := y.val < (r y).val
  let p' (y : ZMod m) := (r y).val < y.val
  have val_ne (y : ZMod m) (h : y ≠ mid) : (r y).val ≠ y.val :=
    fun e => h ((fixed y).mp (ZMod.val_injective m e))
  have flip (y : ZMod m) (hy : y ≠ mid) : p (r y) ↔ ¬p y := by
    have h := val_ne y hy
    simp only [p, hr y]
    omega
  have hmid : ¬p mid := by simp [p, (fixed mid).2 rfl]
  have pair : Fintype.card (Subtype p) = Fintype.card (Subtype p') :=
    Fintype.card_congr ((hr.toPerm r).subtypeEquiv fun y => by
      change p y ↔ p' (r y)
      simp [p, p', hr y])
  have rows : Fintype.card (Subtype p) * 2 = m - 1 := by
    have nonmid (y : ZMod m) : y ≠ mid ↔ p y ∨ p' y := by
      constructor
      · intro hy
        exact (lt_or_gt_of_ne (val_ne y hy)).symm
      · intro h hy
        subst y
        simp [p, p', (fixed mid).2 rfl] at h
    calc
      _ = Fintype.card {y : ZMod m // p y ∨ p' y} := by
        rw [Fintype.card_subtype_or_disjoint p p', ← pair, Nat.mul_two]
        exact fun _ h₁ h₂ y hy => (lt_asymm (h₁ y hy) (h₂ y hy)).elim
      _ = Fintype.card {y : ZMod m // y ≠ mid} :=
        Fintype.card_congr (Equiv.subtypeEquivRight nonmid).symm
      _ = _ := by rw [Fintype.card_subtype_compl (· = mid), Fintype.card_subtype_eq, ZMod.card]
  have orbit_length : Nat.lcm (addOrderOf a) 2 = addOrderOf (2 • a) * 2 := by
    rw [addOrderOf_nsmul, Nat.lcm_eq_mul_div, Nat.mul_comm (addOrderOf a) 2,
      Nat.mul_div_assoc 2 (Nat.gcd_dvd_left _ _), Nat.mul_comm]
  have paired_exp :
      Fintype.card (ZMod n ⧸ AddSubgroup.zmultiples (2 • a)) * Fintype.card (Subtype p) =
        (n * m - n) / Nat.lcm (addOrderOf a) 2 := by
    apply Nat.eq_div_of_mul_eq_left (Nat.lcm_pos (addOrderOf_pos _) (by decide)).ne'
    rw [orbit_length]
    calc
      _ = (Fintype.card (ZMod n ⧸ AddSubgroup.zmultiples (2 • a)) * addOrderOf (2 • a)) *
          (Fintype.card (Subtype p) * 2) := by ac_rfl
      _ = _ := by rw [card_column_mul_order, rows, Nat.mul_sub_left_distrib, Nat.mul_one]
  have middle_exp : Fintype.card (ZMod n ⧸ AddSubgroup.zmultiples a) = n / addOrderOf a :=
    Nat.eq_div_of_mul_eq_left (addOrderOf_pos a).ne' (card_column_mul_order a)
  calc
    _ = Fintype.card ((Subtype p → (ZMod n ⧸ AddSubgroup.zmultiples (2 • a)) → T) ×
        {f : ZMod n → T // ∀ x, f (x + a) = σ (f x)}) :=
      Fintype.card_congr (rowsEquiv a σ hσ mid p fixed flip hmid)
    _ = _ := by
      rw [Fintype.card_prod, Fintype.card_congr (middleRowEquiv a σ), Fintype.card_fun,
        Fintype.card_fun, Fintype.card_fun, ← pow_mul, paired_exp, middle_exp, tileFixedCount]

end cylinder_r2f_odd

/-- **Cylinder fixed-tiling count for the reflection $r^2 f$ when $m$ is odd.** Let $T$ be a
finite set of tile designs, let $n, m \ge 1$ with $m$ odd, and let $\sigma$ be a permutation of
$T$ with $\sigma^2 = 1$. Let $r^2 f$ be the cell map $(x, y) \mapsto (x, -1 - y)$ of
$\mathbb{Z}/n \times \mathbb{Z}/m$, and for $k \ge 0$ let $t_k$ be the number of designs fixed
by $\sigma^k$. Then the cylinder shift sum of $r^2 f$ and $\sigma$ equals
$\sum_{d \mid n} \varphi(d)\, |T|^{(nm - n) / \operatorname{lcm}(d, 2)}\, t_d^{\,n/d}$, where
$d$ runs over the positive divisors of $n$ and $\varphi$ is Euler's totient function.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 31. -/
public theorem cylinder_r2f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Odd m) :
    cylinderShiftSum n m (cellR2F n m) σ =
      ∑ d ∈ n.divisors,
        Nat.totient d * Fintype.card T ^ ((n * m - n) / Nat.lcm d 2) *
          tileFixedCount σ d ^ (n / d) := by
  classical
  let paired (d : ℕ) := Fintype.card T ^ ((n * m - n) / Nat.lcm d 2)
  let middle (d : ℕ) := tileFixedCount σ d ^ (n / d)
  have inv (t : T) : σ (σ t) = t := by simpa [sq] using DFunLike.congr_fun hσ t
  rw [cylinderShiftSum]
  simp_rw [cylinder_r2f_odd.shiftCount n m _ σ inv hm]
  calc
    _ = ∑ d ∈ n.divisors, ∑ a : ZMod n with addOrderOf a = d, paired d * middle d := by
      rw [Finset.sum_fiberwise_eq_sum_filter']
      have mem (a : ZMod n) : addOrderOf a ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨by simpa using addOrderOf_dvd_card (x := a), NeZero.ne n⟩
      simp [mem, paired, middle]
    _ = _ := Finset.sum_congr rfl fun d hd => by
      have dvd : d ∣ Fintype.card (ZMod n) := by simpa using (Nat.mem_divisors.mp hd).1
      simp only [Finset.sum_const, smul_eq_mul, IsAddCyclic.card_addOrderOf_eq_totient dvd,
        paired, middle, Nat.mul_assoc]

end MetaMathlibExt
