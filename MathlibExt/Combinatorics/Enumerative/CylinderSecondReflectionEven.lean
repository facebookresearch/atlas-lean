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
# The second reflection of an even-height cylinder

A horizontal shift followed by the reflection sends `(x, y)` to `(x + a, -1 - y)`.
Pair the rows and restrict a tiling to one row of each pair. Two steps translate that row
by `2 • a`, so its independent tile choices are indexed by the cosets of this translation.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Lemma 26 and Theorem 31, (29a).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

namespace MetaMathlibExt

namespace cylinder_r2f_even

/-- Restrict to one row from each reflected pair. Two steps along a pair cancel the tile action. -/
private theorem row_period {n m : ℕ} {T : Type*} {a : ZMod n} {σ : Equiv.Perm T}
    (hσ : Function.Involutive σ) {F : ZMod n × ZMod m → T}
    (h : ∀ c : ZMod n × ZMod m, F (c.1 + a, -1 - c.2) = σ (F c)) (y : ZMod m) :
    Function.Periodic (fun x => F (x, y)) (2 • a) := by
  intro x
  simpa only [two_nsmul, ← add_assoc, sub_sub_cancel] using
    (h (x + a, -1 - y)).trans ((congrArg σ (h (x, y))).trans (hσ _))

/-- Representatives are the selected rows, with columns taken modulo the two-step translation. -/
private noncomputable def rowPairEquiv {n m : ℕ} {T : Type*} (a : ZMod n) (σ : Equiv.Perm T)
    (hσ : Function.Involutive σ) (p : ZMod m → Prop) [DecidablePred p]
    (flip : ∀ y, p (-1 - y) ↔ ¬p y) :
    {F : ZMod n × ZMod m → T // ∀ c, F (c.1 + a, -1 - c.2) = σ (F c)} ≃
      (Subtype p → (ZMod n ⧸ AddSubgroup.zmultiples (2 • a)) → T) := by
  let Q := ZMod n ⧸ AddSubgroup.zmultiples (2 • a)
  have twoSteps (x : ZMod n) : ((x + a + a : ZMod n) : Q) = (x : Q) := by
    rw [add_assoc, ← two_nsmul, QuotientAddGroup.mk_add,
      (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _), add_zero]
  let extend (g : Subtype p → Q → T) (c : ZMod n × ZMod m) : T :=
    if hy : p c.2 then g ⟨c.2, hy⟩ c.1
    else σ (g ⟨-1 - c.2, (flip _).2 hy⟩ (c.1 + a : ZMod n))
  refine
    { toFun := fun F y => (row_period hσ F.property y.val).lift
      invFun := fun g => ⟨extend g, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨x, y⟩
    by_cases hy : p y
    · simp [extend, hy, flip, -QuotientAddGroup.mk_add, twoSteps]
    · simpa [extend, hy, flip] using (hσ _).symm
  · intro F
    apply Subtype.ext
    funext ⟨x, y⟩
    by_cases hy : p y
    · simp [extend, hy, Function.Periodic.lift_coe]
    · simpa [extend, hy, -QuotientAddGroup.mk_add, Function.Periodic.lift_coe] using
        (congrArg σ (F.property (x, y))).trans (hσ _)
  · intro g
    funext y q
    induction q using QuotientAddGroup.induction_on with
    | _ x => simp [Function.Periodic.lift_coe, extend, y.property]

/-- Doubling a shift converts the horizontal order to half the full orbit length. -/
private theorem orbitLength {n : ℕ} [NeZero n] (a : ZMod n) :
    Nat.lcm (addOrderOf a) 2 = addOrderOf (2 • a) * 2 := by
  rw [addOrderOf_nsmul, Nat.lcm_eq_mul_div, Nat.mul_comm (addOrderOf a) 2,
    Nat.mul_div_assoc 2 (Nat.gcd_dvd_left _ _), Nat.mul_comm]

/-- A shift has one free tile per row pair and two-step column coset. -/
private theorem shiftCount {T : Type*} [Fintype T] [DecidableEq T] (n m : ℕ)
    [NeZero n] [NeZero m] (a : ZMod n) (σ : Equiv.Perm T) (hσ : Function.Involutive σ)
    (hm : Even m) :
    fixedTilingCount (fun c => cellR2F n m (c.1 + a, c.2)) σ =
      Fintype.card T ^ (n * m / Nat.lcm (addOrderOf a) 2) := by
  classical
  let parity := ZMod.castHom (even_iff_two_dvd.mp hm) (ZMod 2)
  let p (y : ZMod m) := parity y = 0
  have flip (y : ZMod m) : p (-1 - y) ↔ ¬p y := by
    change parity (-1 - y) = 0 ↔ parity y ≠ 0
    rw [map_sub, map_neg, map_one]
    exact (by decide : ∀ t : ZMod 2, -1 - t = 0 ↔ t ≠ 0) _
  let Q := ZMod n ⧸ AddSubgroup.zmultiples (2 • a)
  have rows : Fintype.card (Subtype p) * 2 = m := by
    let r : Equiv.Perm (ZMod m) := (Equiv.subLeft (-1 : ZMod m))
    let pair : {y // ¬p y} ≃ Subtype p := r.subtypeEquiv (fun y => (flip y).symm)
    have e : m - Fintype.card (Subtype p) = Fintype.card (Subtype p) := by
      simpa only [Fintype.card_subtype_compl, ZMod.card] using Fintype.card_congr pair
    have bound : Fintype.card (Subtype p) ≤ m := by simpa using Fintype.card_subtype_le p
    omega
  have cols : Fintype.card Q * addOrderOf (2 • a) = n := by
    simpa only [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_zmultiples,
      ZMod.card] using (AddSubgroup.zmultiples (2 • a)).index_mul_card
  calc
    _ = Fintype.card (Subtype p → Q → T) := Fintype.card_congr (rowPairEquiv a σ hσ p flip)
    _ = _ := by
      rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul]
      congr 1
      apply Nat.eq_div_of_mul_eq_left (Nat.lcm_pos (addOrderOf_pos _) (by decide)).ne'
      rw [orbitLength]
      calc
        _ = (Fintype.card Q * addOrderOf (2 • a)) * (Fintype.card (Subtype p) * 2) := by ac_rfl
        _ = _ := congrArg₂ (· * ·) cols rows

end cylinder_r2f_even

/-- **Cylinder fixed-tiling count for the reflection $r^2 f$ when $m$ is even.** Let $T$ be a
finite set of tile designs, let $n, m \ge 1$ with $m$ even, and let $\sigma$ be a permutation of
$T$ with $\sigma^2 = 1$. Let $r^2 f$ be the cell map $(x, y) \mapsto (x, -1 - y)$ of
$\mathbb{Z}/n \times \mathbb{Z}/m$. Then the cylinder shift sum of $r^2 f$ and $\sigma$ equals
$\sum_{d \mid n} \varphi(d)\, |T|^{nm / \operatorname{lcm}(d, 2)}$, where $d$ runs over the
positive divisors of $n$ and $\varphi$ is Euler's totient function.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 31. -/
public theorem cylinder_r2f_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Even m) :
    cylinderShiftSum n m (cellR2F n m) σ =
      ∑ d ∈ n.divisors,
        Nat.totient d * Fintype.card T ^ (n * m / Nat.lcm d 2) := by
  classical
  let ways (d : ℕ) := Fintype.card T ^ (n * m / Nat.lcm d 2)
  have inv (t : T) : σ (σ t) = t := by simpa [sq] using DFunLike.congr_fun hσ t
  rw [cylinderShiftSum]
  simp_rw [cylinder_r2f_even.shiftCount n m _ σ inv hm]
  -- In a cyclic group, precisely φ(d) shifts lie in the fiber of order d.
  calc
    _ = ∑ d ∈ n.divisors, ∑ a : ZMod n with addOrderOf a = d, ways d := by
      rw [Finset.sum_fiberwise_eq_sum_filter']
      have mem (a : ZMod n) : addOrderOf a ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨by simpa using addOrderOf_dvd_card (x := a), NeZero.ne n⟩
      simp [mem, ways]
    _ = _ := Finset.sum_congr rfl fun d hd => by
      have dvd : d ∣ Fintype.card (ZMod n) := by simpa using (Nat.mem_divisors.mp hd).1
      simp only [Finset.sum_const, smul_eq_mul, IsAddCyclic.card_addOrderOf_eq_totient dvd, ways]

end MetaMathlibExt
