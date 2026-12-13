/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
# Square dependencies and the signs of their modular roots
-/

namespace SieveSigns
open Finset
open scoped symmDiff
private abbrev N : ℕ :=
  1649

private abbrev Z :=
  ZMod N

private def L : Finset ℕ :=
  { 41, 42, 43, 47, 57, 58, 65, 73, 89, 93, 103, 107 }

private def g (x : ℕ) : ℕ :=
  x ^ 2 - N

private def W (u : Finset ℕ) : ℕ :=
  ∏ x ∈ u, g x

private def X (u : Finset ℕ) : ℕ :=
  ∏ x ∈ u, x

private def Y (u : Finset ℕ) : ℕ :=
  (W u).sqrt

private def dep (u : Finset ℕ) : Prop :=
  Y u ^ 2 = W u

private instance instDecDep (u : Finset ℕ) : Decidable (dep u) :=
  inferInstanceAs (Decidable (Y u ^ 2 = W u))

private def sign (u : Finset ℕ) : Z :=
  (X u : Z) * (Y u : Z)⁻¹

private lemma cover (u v : Finset ℕ) (f : ℕ → ℕ) :
    u.prod f * v.prod f = (u ∆ v).prod f * ((u ∩ v).prod f) ^ 2 := by
  rw [← prod_union_inter, symmDiff_eq_sup_sdiff_inf, pow_two, ← mul_assoc,
    prod_sdiff (show u ∩ v ⊆ u ∪ v from inter_subset_left.trans subset_union_left)]

private lemma members (u : Finset ℕ) (hu : u ⊆ L) :
    0 < W u ∧ IsUnit (W u : Z) ∧ (X u : Z) ^ 2 = (W u : Z) := by
  have e : ∀ x ∈ L, 0 < g x ∧ IsUnit (g x : Z) ∧ (x : Z) ^ 2 = g x := by
    intro x hx
    have h :=
      (by decide +kernel : ∀ x ∈ L, 0 < g x ∧ (g x).Coprime N ∧ (x : Z) ^ 2 = g x) x hx
    exact ⟨h.1, (ZMod.isUnit_iff_coprime ..).mpr h.2.1, h.2.2⟩
  refine ⟨prod_pos (fun x hx => (e x (hu hx)).1), ?_, ?_⟩
  · rw [W, Nat.cast_prod]
    induction u using Finset.induction_on with
    | empty => rw [prod_empty]; exact isUnit_one
    | @insert x u hx ih =>
      rw [prod_insert hx]
      exact
        ((e x (hu (mem_insert_self ..))).2.1).mul
          (ih (Subset.trans (subset_insert ..) hu))
  · rw [X, W, Nat.cast_prod, Nat.cast_prod, ← prod_pow]
    exact prod_congr rfl fun x hx => (e x (hu hx)).2.2

private lemma yUnit (u : Finset ℕ) (hu : u ⊆ L) (d : dep u) : IsUnit (Y u : Z) := by
  have h := (members u hu).2.1
  rw [← show Y u ^ 2 = W u from d, Nat.cast_pow, pow_two] at h
  exact isUnit_of_mul_isUnit_left h

private lemma signEq (u : Finset ℕ) (hu : u ⊆ L) (d : dep u) :
    sign u * (Y u : Z) = (X u : Z) := by
  rw [sign, mul_assoc, ZMod.inv_mul_of_unit _ (yUnit u hu d), mul_one]

private lemma join (u v : Finset ℕ) (hu : u ⊆ L) (hv : v ⊆ L) (du : dep u) (dv : dep v) :
    dep (u ∆ v) ∧ sign (u ∆ v) = sign u * sign v := by
  let i := u ∩ v; let w := u ∆ v; have hi : i ⊆ L := inter_subset_left.trans hu
  have hw : w ⊆ L := symmDiff_subset_union.trans (union_subset hu hv)
  have pos : 0 < W i := (members i hi).1
  have e : W u * W v = W w * W i ^ 2 := cover u v g
  rw [← show Y u ^ 2 = W u from du, ← show Y v ^ 2 = W v from dv, ← mul_pow] at e
  have div : W i ∣ Y u * Y v :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨W w, by rw [e, mul_comm (W w)]⟩
  obtain ⟨h, hh⟩ := div
  have hsq : h ^ 2 = W w := by
    rw [hh, mul_pow, mul_comm (W i ^ 2)] at e
    exact Nat.eq_of_mul_eq_mul_right (pow_pos pos 2) e
  have y : Y w = h := by change (W w).sqrt = h; rw [← hsq, Nat.sqrt_eq']
  have dw : dep w := by change Y w ^ 2 = W w; rw [y, hsq]
  have c : Y u * Y v = Y w * W i := by rw [hh, y, mul_comm]
  refine ⟨dw, ?_⟩; change sign w = _; apply (yUnit w hw dw).mul_right_cancel
  rw [signEq w hw dw]; apply ((members i hi).2.1).mul_right_cancel
  have cast : ((Y u : Z) * Y v) = Y w * (W i : Z) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := Z)) c
  have ci : (X i : Z) ^ 2 = (W i : Z) := (members i hi).2.2
  have x : (X u : Z) * X v = X w * (X i : Z) ^ 2 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, X, id_eq, w, i] using
      congrArg (Nat.cast (R := Z)) (cover u v id)
  calc
    (X w : Z) * W i = (X u : Z) * X v := by rw [← ci, x]
    _ = (sign u * Y u) * (sign v * Y v) := by rw [signEq u hu du, signEq v hv dv]
    _ = (sign u * sign v * Y w) * (W i : Z) := by
      linear_combination sign u * sign v * cast

private def deps :=
  L.powerset.filter dep

private def splits (q : ℕ) :=
  deps.filter (fun U => (sign U).val = q)

private def free : Finset ℕ :=
  { 43, 57, 58, 65, 73, 89, 93, 103, 107 }

private def pivot : Finset ℕ :=
  { 41, 42, 47 }

private lemma memDeps {u : Finset ℕ} : u ∈ deps ↔ u ⊆ L ∧ dep u := by simp [deps]

private lemma addDeps {u v : Finset ℕ} (h : u ∈ deps) (j : v ∈ deps) :
    u ∆ v ∈ deps ∧ sign (u ∆ v) = sign u * sign v := by
  obtain ⟨a, b⟩ := memDeps.mp h
  obtain ⟨c, d⟩ := memDeps.mp j; have g := join u v a c b d
  exact ⟨memDeps.mpr ⟨symmDiff_subset_union.trans (union_subset a c), g.1⟩, g.2⟩

private lemma interXor (u v : Finset ℕ) : (u ∆ v) ∩ free = (u ∩ free) ∆ (v ∩ free) := by
  ext x; simp only [mem_inter, mem_symmDiff]; tauto

private lemma freeInj {u v : Finset ℕ} (a : u ∈ deps) (b : v ∈ deps)
    (h : u ∩ free = v ∩ free) : u = v := by
  let t := u ∆ v; have e : t ∩ free = ∅ := by rw [interXor, h, symmDiff_self]; rfl
  have c := memDeps.mp (addDeps a b).1
  have sub : t ⊆ pivot := by
    intro x hx; have l := c.1 hx
    have n : x ∉ free := fun hf => (notMem_empty x) (e ▸ mem_inter.mpr ⟨hx, hf⟩)
    exact (by decide +kernel : ∀ x ∈ L, x ∉ free → x ∈ pivot) x l n
  have none : ∀ t ∈ pivot.powerset, dep t → t = ∅ := by decide +kernel
  exact symmDiff_eq_bot.mp (none t (mem_powerset.mpr sub) c.2)

private lemma freeBij : ∃ e : deps ≃ free.powerset, ∀ u, (e u).val = u.val ∩ free := by
  let f : deps → free.powerset := fun u =>
    ⟨u.val ∩ free, mem_powerset.mpr inter_subset_right⟩
  have sur (t : Finset ℕ) (ht : t ⊆ free) : ∃ u ∈ deps, u ∩ free = t := by
    induction t using Finset.induction_on with
    | empty => exact ⟨∅, memDeps.mpr ⟨empty_subset _, by decide⟩, empty_inter _⟩
    | @insert x t hx
      ih =>
      obtain ⟨u, hu, e⟩ := ih ((subset_insert ..).trans ht)
      have lift :
        ∀ x ∈ free,
          ∃ w ∈ pivot.powerset,
            dep (insert x w) ∧ insert x w ⊆ L ∧ insert x w ∩ free = { x } :=
        by decide +kernel
      obtain ⟨w, _, d, l, q⟩ := lift x (ht (mem_insert_self ..))
      refine ⟨insert x w ∆ u, (addDeps (memDeps.mpr ⟨l, d⟩) hu).1, ?_⟩
      rw [interXor, q, e]; ext z; simp only [mem_symmDiff, mem_insert, mem_singleton]
      grind
  refine
    ⟨Equiv.ofBijective f
        ⟨fun u v h => Subtype.ext (freeInj u.prop v.prop (congrArg Subtype.val h)), ?_⟩,
      fun _ => rfl⟩
  rintro ⟨t, ht⟩; obtain ⟨u, h, e⟩ := sur t (mem_powerset.mp ht)
  exact ⟨⟨u, h⟩, Subtype.ext e⟩

private lemma signs (u : Finset ℕ) (h : u ∈ deps) : sign u ^ 2 = 1 := by
  obtain ⟨hu, d⟩ := memDeps.mp h; apply ((yUnit u hu d).pow 2).mul_right_cancel
  rw [← mul_pow, signEq u hu d, one_mul, (members u hu).2.2, ← Nat.cast_pow, d]

private def roots : Finset ℕ :=
  { 1, 290, 1359, 1648 }

private lemma rootSet {z : Z} : z ^ 2 = 1 ↔ z.val ∈ roots := by revert z; decide +kernel

private lemma fiber (r : ℕ) (hr : r ∈ roots) : (splits r).card = (splits 1).card := by
  have witness :
    ∀ r ∈ roots,
      ∃ u ∈ ({∅, { 57 }, { 41, 89 }, { 41, 107 }} : Finset (Finset ℕ)),
        u ⊆ L ∧ dep u ∧ (sign u).val = r :=
    by decide +kernel
  obtain ⟨u, _, l, d, e⟩ := witness r hr; have hu := memDeps.mpr ⟨l, d⟩
  have sq := signs u hu
  have t (v : Finset ℕ) : u ∆ (u ∆ v) = v := by ext x; simp only [mem_symmDiff]; tauto
  let f : (splits r) → splits 1 := fun v =>
    ⟨u ∆ v.val, by
      obtain ⟨v0, v1⟩ := mem_filter.mp v.prop; have a := addDeps hu v0
      have same : sign v.val = sign u := ZMod.val_injective N (v1.trans e.symm)
      exact mem_filter.mpr ⟨a.1, by rw [a.2, same, ← pow_two, sq]; decide⟩⟩
  let g : (splits 1) → splits r := fun v =>
    ⟨u ∆ v.val, by
      obtain ⟨v0, v1⟩ := mem_filter.mp v.prop; have a := addDeps hu v0
      have one : sign v.val = 1 :=
        ZMod.val_injective N (v1.trans (by decide : 1 = (1 : Z).val))
      exact mem_filter.mpr ⟨a.1, by rw [a.2, one, mul_one, e]⟩⟩
  exact
    Finset.card_eq_of_equiv
      (⟨f, g, fun v => Subtype.ext (t v.val), fun v => Subtype.ext (t v.val)⟩ : _ ≃ _)

private lemma fiberSize (q : ℕ) (h : q ∈ roots) : (splits q).card = 128 := by
  obtain ⟨e, _⟩ := freeBij; have num := Finset.card_eq_of_equiv e
  change deps.card = free.powerset.card at num
  rw [card_powerset, show free.card = 9 by decide] at num
  have tot :=
    Finset.card_eq_sum_card_fiberwise (f := fun u => (sign u).val) (s := deps) (t :=
      roots) (fun u hu => rootSet.mp (signs u hu))
  change deps.card = ∑ q ∈ roots, (splits q).card at tot
  rw [sum_congr rfl (fun q hq => fiber q hq), sum_const, show roots.card = 4 by decide,
    nsmul_eq_mul] at tot
  rw [fiber q h]; omega

private lemma smoothWindow :
    (Icc 41 128).filter (fun x : ℕ => x.Coprime N ∧ ∀ q ∈ (g x).primeFactors, q ≤ 23) =
      L :=
  by decide +kernel

private def gcdOut (u : Finset ℕ) : ℕ :=
  Int.gcd ((X u : ℤ) - (Y u : ℤ)) N

private lemma extract (u : Finset ℕ) (du : u ∈ deps) :
    gcdOut u = ((sign u).val + N - 1).gcd N := by
  obtain ⟨h, d⟩ := memDeps.mp du; let a : ℤ := (X u : ℤ) - Y u
  let b : ℕ := (sign u).val + N - 1
  have z : (a : Z) = ((b : Z) * (Y u : Z)) := by
    dsimp only [a, b]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_sub (by exact Nat.le_add_left_of_le (by decide : 1 ≤ N)), Nat.cast_add,
      Nat.cast_one, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, sub_mul, one_mul,
      signEq u h d]
  have byDiv (q : ℕ) (hq : q ∣ N) : (q : ℤ) ∣ a ↔ q ∣ b := by
    let f : Z →+* ZMod q := ZMod.castHom hq _; have zz := congrArg f z
    rw [map_intCast, map_mul, map_natCast, map_natCast] at zz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]; rw [zz]
    have yu : IsUnit (Y u : ZMod q) := by
      simpa only [map_natCast] using (yUnit u h d).map f
    exact
      ⟨fun eq => yu.mul_right_cancel (eq.trans (zero_mul _).symm), fun eq => by
        rw [eq, zero_mul]⟩
  change a.gcd (N : ℤ) = b.gcd N; apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · apply (byDiv _ (show a.gcd (N : ℤ) ∣ N from Nat.gcd_dvd_right ..)).mp
      exact Int.gcd_dvd_left ..
    · exact Nat.gcd_dvd_right ..
  · change b.gcd N ∣ a.natAbs.gcd N; apply Nat.dvd_gcd
    · exact Int.natCast_dvd.mp ((byDiv _ (Nat.gcd_dvd_right ..)).mpr (Nat.gcd_dvd_left ..))
    · exact Nat.gcd_dvd_right ..

private lemma gcdCard (q : ℕ) (hq : q ∈ roots) :
    (deps.filter (fun u => gcdOut u = (q + N - 1).gcd N)).card = 128 := by
  have inj : ∀ a ∈ roots, ∀ b ∈ roots, (a + N - 1).gcd N = (b + N - 1).gcd N → a = b := by
    decide +kernel
  have e : deps.filter (fun u => gcdOut u = (q + N - 1).gcd N) = splits q := by
    unfold splits; apply filter_congr; intro u hu; rw [extract u hu]
    exact ⟨inj _ (rootSet.mp (signs u hu)) q hq, fun h => by rw [h]⟩
  rw [e]; exact fiberSize q hq

/-- **Square dependencies for the quadratic sieve at 1649.**
For $41\le x\le128$, retain the integers prime to 1649 for which
$x^2-1649$ has no prime factor above 23. There are twelve. For a subset
whose product of these differences is square, divide the product of its
$x$ values by the positive square root, modulo 1649. This gives a square
root of one and takes symmetric difference to multiplication. Projection
onto nine free positions gives all subsets of those positions exactly
once, so the dependency space has binary dimension nine. Each of the
four roots has 128 preimages, counting the empty dependency. Taking the
gcd of the difference of the two integer products with 1649 gives each
of 1, 17, 97 and 1649 exactly 128 times.

Source: Carl Pomerance, [Smooth numbers and the quadratic sieve](https://library.slmath.org/books/Book44/files/03carl.pdf#page=2),
pp. 70–73. The chapter factors 1649 using two relations. The complete
dependency space and its four sign fibers for this window are derived here. -/
public theorem square_dependency_signs_in_the_1649_sieve :
    let N : ℕ := 1649
    let g (x : ℕ) := x ^ 2 - N
    let L : Finset ℕ := { 41, 42, 43, 47, 57, 58, 65, 73, 89, 93, 103, 107 }
    let F : Finset ℕ := { 43, 57, 58, 65, 73, 89, 93, 103, 107 }
    let X (u : Finset ℕ) : ℕ := ∏ x ∈ u, x
    let W (u : Finset ℕ) : ℕ := ∏ x ∈ u, g x
    let Y (u : Finset ℕ) : ℕ := (W u).sqrt
    let D := L.powerset.filter (fun u => Y u ^ 2 = W u)
    let s (u : Finset ℕ) : ZMod N := (X u : ZMod N) * (Y u : ZMod N)⁻¹
    (Icc 41 128).filter (fun x : ℕ => x.Coprime N ∧ ∀ q ∈ (g x).primeFactors, q ≤ 23) =
        L ∧
      (∃ e : D ≃ F.powerset, ∀ u, (e u).val = u.val ∩ F) ∧
        D.card = 512 ∧
          (∀ u ∈ D, ∀ v ∈ D, u ∆ v ∈ D ∧ s (u ∆ v) = s u * s v) ∧
            (∀ u ∈ D, IsUnit (Y u : ZMod N) ∧ s u ^ 2 = 1) ∧
              (∀ q ∈ ({ 1, 290, 1359, 1648 } : Finset ℕ),
                  (D.filter (fun u => (s u).val = q)).card = 128) ∧
                ∀ q ∈ ({ 1, 17, 97, 1649 } : Finset ℕ),
                  (D.filter (fun u => Int.gcd ((X u : ℤ) - Y u) N = q)).card = 128 := by
  intro _ _ _ _ _ _ _ _ _
  refine
    ⟨smoothWindow, freeBij, ?_, fun _ h _ t => addDeps h t, fun u h =>
      ⟨yUnit _ (memDeps.mp h).1 (memDeps.mp h).2, signs u h⟩, fiberSize, ?_⟩
  · obtain ⟨e, _⟩ := freeBij; exact (Finset.card_eq_of_equiv e).trans (by decide +kernel)
  · intro q h
    obtain ⟨t, ht, rfl⟩ :=
      (by decide +kernel :
          ∀ q ∈ ({ 1, 17, 97, 1649 } : Finset ℕ), ∃ t ∈ roots, (t + N - 1).gcd N = q)
        q h
    exact gcdCard t ht


end SieveSigns
