/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SquareGridQuarterTurnOdd
import MathlibExt.Combinatorics.Enumerative.RectangularTorusHalfTurnEvenEven
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring

/-!
# Quarter-turn counts for even square tori

On the positive even `n × n` torus, a shift before a quarter-turn has two fixed cells,
one two-cycle and `(n² - 4) / 4` four-cycles when the sum of the shift coordinates is odd.
Otherwise all its cycles have size four. Each cycle is colored from a single tile fixed
by the corresponding power of the tile permutation `σ`, where `σ ^ 4 = 1`.

For the same hypotheses, swapping coordinates carries each shifted inverse quarter-turn to
its forward counterpart with the two shift coordinates exchanged and `σ` unchanged. The
bijection of shifts then gives the same total for the inverse and forward turns.

## References

* Peter Kagey and William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, pp. 1–35, Lemma 25 (pp. 16–17) and
  Theorem 20 (p. 12) and Theorem 39, Equation (42b) (pp. 26–28).
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
* The cycle coloring uses `fixedTilingsCongr` from
  `MathlibExt.Combinatorics.Enumerative.SquareGridQuarterTurnOdd` and extends that module's
  propagation of a seed color along a cycle to arbitrary positive cycle lengths. The inverse
  turn reuses that module's `prodComm_cellR3` and the forward torus count; the source gets the
  equality of the two totals by taking inverses instead (Theorem 39, p. 27).
-/

open Function
open scoped BigOperators

namespace MetaMathlibExt

namespace EvenTorusQuarterTurn

private abbrev Orbit {A : Type*} (f : Equiv.Perm A) := Quotient (Equiv.Perm.SameCycle.setoid f)

private def orbitOf {A : Type*} (f : Equiv.Perm A) (a : A) : Orbit f := Quotient.mk _ a

private noncomputable def period {A : Type*} (f : Equiv.Perm A) (q : Orbit f) : ℕ :=
  minimalPeriod f q.out

private theorem period_pos {A : Type*} [Finite A] (f : Equiv.Perm A) (q : Orbit f) :
    0 < period f q := by
  apply IsPeriodicPt.minimalPeriod_pos (orderOf_pos f)
  simp [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]

private theorem period_pow {A : Type*} [Finite A] (f : Equiv.Perm A) (q : Orbit f) (m : ℕ) :
    (f ^ (m % period f q)) q.out = (f ^ m) q.out := by
  simp only [Equiv.Perm.coe_pow, period, iterate_mod_minimalPeriod_eq]

-- A cycle is enumerated by iterating from the representative of its `SameCycle` class.
private noncomputable def orbitCells {A : Type*} [Finite A] (f : Equiv.Perm A) (q : Orbit f) :
    Fin (period f q) ≃ {a : A // orbitOf f a = q} := by
  refine Equiv.ofBijective (fun i => ⟨(f ^ i.val) q.out, ?_⟩) ⟨?_, ?_⟩
  · exact (Quotient.sound ((Equiv.Perm.sameCycle_pow_left).2
      (Equiv.Perm.SameCycle.refl _ _))).trans (Quotient.out_eq q)
  · intro i j hij
    apply Fin.ext
    apply iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
    simpa only [Equiv.Perm.coe_pow] using congrArg Subtype.val hij
  · intro a
    have hq : orbitOf f q.out = orbitOf f a.val := (Quotient.out_eq q).trans a.prop.symm
    have hs : f.SameCycle q.out a.val := Quotient.exact hq
    obtain ⟨m, hm⟩ := hs.exists_nat_pow_eq
    exact ⟨⟨m % period f q, Nat.mod_lt _ (period_pos f q)⟩,
      Subtype.ext ((period_pow f q m).trans hm)⟩

private noncomputable def boardEquiv {A : Type*} [Finite A] (f : Equiv.Perm A) :
    (Σ q : Orbit f, Fin (period f q)) ≃ A :=
  (Equiv.sigmaCongrRight (orbitCells f)).trans (Equiv.sigmaFiberEquiv (orbitOf f))

private theorem finRotate_val {d : ℕ} (i : Fin d) :
    (finRotate d i).val = (i.val + 1) % d := by
  rw [finRotate_apply, Fin.val_add]
  change (i.val + 1 % d) % d = _
  rw [Nat.add_mod_mod]

private theorem boardEquiv_step {A : Type*} [Finite A] (f : Equiv.Perm A)
    (c : Σ q : Orbit f, Fin (period f q)) :
    boardEquiv f ⟨c.1, finRotate _ c.2⟩ = f (boardEquiv f c) := by
  change (f ^ (finRotate _ c.2).val) c.1.out = f ((f ^ c.2.val) c.1.out)
  rw [finRotate_val, period_pow, pow_succ', Equiv.Perm.mul_apply]

-- Restrict a coloring to index zero; extend by applying successive powers of σ.
private def cycleColors {T : Type*} (σ : Equiv.Perm T) {d : ℕ} (hd : 0 < d) :
    {F : Fin d → T // ∀ i, F (finRotate d i) = σ (F i)} ≃ {t : T // (σ ^ d) t = t} := by
  letI : NeZero d := ⟨hd.ne'⟩
  let z : Fin d := 0
  have propagate (F : Fin d → T) (hF : Semiconj F (finRotate d) σ) (i : Fin d) :
      F i = (σ ^ i.val) (F z) := by
    have h := hF.iterate_right i.val z
    rw [← finCycle_eq_finRotate_iterate (k := i), ← Equiv.Perm.coe_pow] at h
    simpa [z, finCycle_apply] using h
  refine
    { toFun := fun F => ⟨F.val z, ?_⟩
      invFun := fun t => ⟨fun i => (σ ^ i.val) t.val, ?_⟩
      left_inv := fun F => Subtype.ext (funext fun i => (propagate F.val F.prop i).symm)
      right_inv := fun t => Subtype.ext (by simp [z]) }
  · let i : Fin d := ⟨d - 1, by omega⟩
    have hs : d - 1 + 1 = d := Nat.sub_add_cancel hd
    have hi : finRotate d i = z := Fin.ext (by
      rw [finRotate_val]
      change (d - 1 + 1) % d = 0
      rw [hs, Nat.mod_self])
    have hpow : σ ^ d = σ * σ ^ i.val := by
      rw [← pow_succ', show i.val + 1 = d from hs]
    rw [hpow, Equiv.Perm.mul_apply, ← propagate F.val F.prop i, ← F.prop i, hi]
  · intro i
    change (σ ^ (finRotate d i).val) t.val = σ ((σ ^ i.val) t.val)
    rw [finRotate_val, ← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hi : i.val + 1 = d
    · simp [hi, t.prop]
    · rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]

private def splitColors {Q T : Type*} {d : Q → ℕ} (σ : Equiv.Perm T) :
    {F : (Σ q, Fin (d q)) → T // ∀ c, F ⟨c.1, finRotate _ c.2⟩ = σ (F c)} ≃
      (∀ q, {F : Fin (d q) → T // ∀ i, F (finRotate _ i) = σ (F i)}) :=
  calc
    _ ≃ {F : (q : Q) → Fin (d q) → T // ∀ q i, F q (finRotate _ i) = σ (F q i)} :=
      Equiv.subtypeEquiv (Equiv.piCurry (fun _ _ => T)) fun _ =>
        ⟨fun h q i => h ⟨q, i⟩, fun h (c : Σ q, Fin (d q)) => h c.1 c.2⟩
    _ ≃ _ := Equiv.subtypePiEquivPi (p := fun q (F : Fin (d q) → T) =>
      ∀ i, F (finRotate _ i) = σ (F i))

private noncomputable def tilingSeeds {A T : Type*} [Finite A]
    (f : Equiv.Perm A) (σ : Equiv.Perm T) :
    {F : A → T // ∀ c, F (f c) = σ (F c)} ≃
      (∀ q : Orbit f, {t : T // (σ ^ period f q) t = t}) :=
  (fixedTilingsCongr (boardEquiv f) _ _ (boardEquiv_step f) σ).symm.trans
    ((splitColors σ).trans
      (Equiv.piCongrRight fun q => cycleColors σ (period_pos f q)))

private theorem period_eq_of_sameCycle {A : Type*} [Finite A] (f : Equiv.Perm A)
    {a b : A} (h : f.SameCycle a b) : minimalPeriod f a = minimalPeriod f b := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  have hp : IsPeriodicPt f (orderOf f) a := by
    simp [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  simpa only [Equiv.Perm.coe_pow] using
    (minimalPeriod_apply_iterate (mk_mem_periodicPts (orderOf_pos f) hp) m).symm

private theorem period_boardEquiv {A : Type*} [Finite A] (f : Equiv.Perm A)
    (c : Σ q : Orbit f, Fin (period f q)) : minimalPeriod f (boardEquiv f c) = period f c.1 := by
  change minimalPeriod f ((f ^ c.2.val) c.1.out) = minimalPeriod f c.1.out
  exact (period_eq_of_sameCycle f (Equiv.Perm.sameCycle_pow_right.2
    (Equiv.Perm.SameCycle.refl _ _))).symm

private theorem period_dvd_four {A : Type*} (f : Equiv.Perm A) (hf : f ^ 4 = 1) (a : A) :
    minimalPeriod f a ∣ 4 := by
  change MulAction.period f a ∣ 4
  exact (MulAction.period_dvd_orderOf f a).trans (orderOf_dvd_of_pow_eq_one hf)

private theorem period_cases {A : Type*} (f : Equiv.Perm A) (hf : f ^ 4 = 1) (a : A) :
    minimalPeriod f a = 1 ∨ minimalPeriod f a = 2 ∨ minimalPeriod f a = 4 := by
  have hd := period_dvd_four f hf a
  rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.dvd_prime_pow Nat.prime_two] at hd
  obtain ⟨k, hk, he⟩ := hd
  obtain rfl | hk' := Nat.eq_zero_or_pos k
  · simp [he]
  obtain h | h : k = 1 ∨ k = 2 := by omega
  · simp [he, h]
  · simp [he, h]

private theorem card_period {A : Type*} [Fintype A] (f : Equiv.Perm A)
    [Fintype (Orbit f)] (d : ℕ) [DecidablePred (fun q : Orbit f => period f q = d)]
    [DecidablePred (fun a : A => minimalPeriod f a = d)] :
    Fintype.card {a : A // minimalPeriod f a = d} =
      Fintype.card {q : Orbit f // period f q = d} * d := by
  let e := (Equiv.subtypeEquiv (q := fun a : A => minimalPeriod f a = d) (boardEquiv f) (fun c =>
    iff_of_eq (congrArg (· = d) (period_boardEquiv f c).symm))).symm.trans
    (Equiv.subtypeSigmaEquiv (fun q => Fin (period f q)) (fun q => period f q = d))
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [show (∑ i : {q : Orbit f // period f q = d}, period f i.val) =
      ∑ _i : {q : Orbit f // period f q = d}, d from Finset.sum_congr rfl fun i _ => i.prop]
  simp

private theorem card_period_one {A : Type*} [Fintype A] [DecidableEq A] (f : Equiv.Perm A)
    [DecidablePred (fun a : A => minimalPeriod f a = 1)] :
    Fintype.card {a : A // minimalPeriod f a = 1} = Fintype.card {a : A // f a = a} :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => minimalPeriod_eq_one_iff_isFixedPt)

private theorem card_period_two_four {A : Type*} [Fintype A] [DecidableEq A] (f : Equiv.Perm A)
    (hf : f ^ 4 = 1) [DecidablePred (fun a : A => minimalPeriod f a = 2)]
    [DecidablePred (fun a : A => minimalPeriod f a = 4)] :
    (Fintype.card {a : A // minimalPeriod f a = 2} =
      Fintype.card {a : A // (f ^ 2) a = a} - Fintype.card {a : A // f a = a}) ∧
    (Fintype.card {a : A // minimalPeriod f a = 4} =
      Fintype.card A - Fintype.card {a : A // (f ^ 2) a = a}) := by
  classical
  have hfix (a : A) : (f ^ 2) a = a ↔ minimalPeriod f a ∣ 2 := by
    simpa only [Equiv.Perm.coe_pow, IsPeriodicPt, IsFixedPt] using
      (isPeriodicPt_iff_minimalPeriod_dvd (f := f) (x := a) (n := 2))
  have h1 (a : A) : f a = a ↔ minimalPeriod f a = 1 :=
    minimalPeriod_eq_one_iff_isFixedPt.symm
  have h2 (a : A) : ((f ^ 2) a = a ∧ f a ≠ a) ↔ minimalPeriod f a = 2 := by
    rcases period_cases f hf a with h | h | h <;> simp [hfix, h1, h]
  have h4 (a : A) : (f ^ 2) a ≠ a ↔ minimalPeriod f a = 4 := by
    rcases period_cases f hf a with h | h | h <;> simp [hfix, h]
  have hadd := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun a : A => (f ^ 2) a = a) (fun a => f a = a)
  have hleft : ((Finset.univ.filter fun a : A => (f ^ 2) a = a).filter fun a => f a = a) =
      Finset.univ.filter fun a => f a = a := by
    ext a
    have hi : f a = a → (f ^ 2) a = a := fun h => by simp [hfix, (h1 a).mp h]
    simpa using (and_iff_right_of_imp hi : ((f ^ 2) a = a ∧ f a = a) ↔ f a = a)
  have hright : ((Finset.univ.filter fun a : A => (f ^ 2) a = a).filter fun a => f a ≠ a) =
      Finset.univ.filter fun a => minimalPeriod f a = 2 := by
    ext a
    simpa using h2 a
  have hfour : Fintype.card {a : A // (f ^ 2) a ≠ a} =
      Fintype.card {a : A // minimalPeriod f a = 4} :=
    Fintype.card_congr (Equiv.subtypeEquivRight h4)
  rw [hleft, hright, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype] at hadd
  refine ⟨by omega, hfour.symm.trans ?_⟩
  exact Fintype.card_subtype_compl (fun a : A => (f ^ 2) a = a)

private theorem tileFixedCount_four {T : Type*} [Fintype T] [DecidableEq T]
    (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) : tileFixedCount σ 4 = Fintype.card T := by
  unfold tileFixedCount
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun t => by simp [hσ])

-- Each orbit of length d contributes one factor `tileFixedCount σ d`.
private theorem fixed_count_of_order_four {A T : Type*} [Fintype A] [DecidableEq A]
    [Fintype T] [DecidableEq T] (f : Equiv.Perm A) (hf : f ^ 4 = 1)
    (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) :
    Fintype.card {F : A → T // ∀ c, F (f c) = σ (F c)} =
      Fintype.card T ^ ((Fintype.card A - Fintype.card {a : A // (f ^ 2) a = a}) / 4) *
        tileFixedCount σ 1 ^ Fintype.card {a : A // f a = a} *
        tileFixedCount σ 2 ^ ((Fintype.card {a : A // (f ^ 2) a = a} -
          Fintype.card {a : A // f a = a}) / 2) := by
  classical
  let : Fintype (Orbit f) := Fintype.ofFinite _
  let key (q : Orbit f) : Fin 5 := ⟨period f q, by
    rcases period_cases f hf q.out with h | h | h <;> simp [period, h]⟩
  have hk (d : Fin 5) : Fintype.card {q // key q = d} =
      Fintype.card {q : Orbit f // period f q = d.val} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Fin.val_inj.symm)
  have hc (d : Fin 5) : Fintype.card {a : A // minimalPeriod f a = d.val} =
      Fintype.card {q // key q = d} * d.val := by rw [hk, card_period]
  have hzero : Fintype.card {q // key q = 0} = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun ⟨q, hq⟩ => (period_pos f q).ne' (congrArg Fin.val hq)⟩
  have hthree : Fintype.card {q // key q = 3} = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun ⟨q, hq⟩ => ?_⟩
    have h : period f q = 3 := congrArg Fin.val hq
    have hp := period_dvd_four f hf q.out
    change period f q ∣ 4 at hp
    rw [h] at hp
    exact (by decide : ¬ 3 ∣ 4) hp
  have h1 := hc 1
  have h2 := hc 2
  have h4 := hc 4
  have hcounts := card_period_two_four f hf
  change Fintype.card {a : A // minimalPeriod f a = 1} = _ * 1 at h1
  change Fintype.card {a : A // minimalPeriod f a = 2} = _ * 2 at h2
  change Fintype.card {a : A // minimalPeriod f a = 4} = _ * 4 at h4
  rw [Nat.mul_one, card_period_one] at h1
  obtain ⟨hfix2, hfix4⟩ := hcounts
  rw [hfix2] at h2
  rw [hfix4] at h4
  have h2' : Fintype.card {q // key q = 2} =
      (Fintype.card {a : A // (f ^ 2) a = a} - Fintype.card {a : A // f a = a}) / 2 := by omega
  have h4' : Fintype.card {q // key q = 4} =
      (Fintype.card A - Fintype.card {a : A // (f ^ 2) a = a}) / 4 := by omega
  calc
    Fintype.card {F : A → T // ∀ c, F (f c) = σ (F c)} =
        ∏ q : Orbit f, tileFixedCount σ (period f q) := by
      rw [Fintype.card_congr (tilingSeeds f σ), Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro q _
      exact Fintype.card_congr (Equiv.refl _)
    _ = ∏ d : Fin 5, tileFixedCount σ d.val ^ Fintype.card {q // key q = d} := by
      rw [← Fintype.prod_fiberwise' key (fun d => tileFixedCount σ d.val)]
      simp only [Finset.prod_const, Finset.card_univ]
    _ = _ := by
      rw [Fin.prod_univ_five, ← h1, h2', h4', hzero, hthree]
      simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 5).val = 2 by decide,
        show (4 : Fin 5).val = 4 by decide, pow_zero, one_mul, mul_one, tileFixedCount_four σ hσ]
      ac_rfl

private def shiftedTurn (n : ℕ) (a b : ZMod n) : Equiv.Perm (ZMod n × ZMod n) where
  toFun c := cellR n (c.1 + a, c.2 + b)
  invFun c := (c.2 - a, -1 - c.1 - b)
  left_inv c := Prod.ext (by simp [cellR]) (by dsimp [cellR]; ring)
  right_inv c := Prod.ext (by dsimp [cellR]; ring) (by simp [cellR])

private theorem shiftedTurn_sq (n : ℕ) (a b : ZMod n) (c : ZMod n × ZMod n) :
    (shiftedTurn n a b ^ 2) c = (-1 - c.1 - (a + b), -1 - c.2 - (b - a)) := by
  rw [pow_two, Equiv.Perm.mul_apply]
  apply Prod.ext
  · change -1 - ((c.1 + a) + b) = -1 - c.1 - (a + b)
    ring
  · change -1 - (c.2 + b) + a = -1 - c.2 - (b - a)
    ring

private theorem shiftedTurn_four (n : ℕ) (a b : ZMod n) : shiftedTurn n a b ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two]
  ext c : 1
  rw [Equiv.Perm.mul_apply, shiftedTurn_sq, shiftedTurn_sq, Equiv.Perm.one_apply]
  apply Prod.ext <;> dsimp <;> ring

private theorem card_fix_shiftedTurn (n : ℕ) [NeZero n] (hn : Even n) (a b : ZMod n) :
    Fintype.card {c // shiftedTurn n a b c = c} = if Odd (a + b).val then 2 else 0 := by
  let e : {c // shiftedTurn n a b c = c} ≃ {x : ZMod n // x = -1 - x - (a + b)} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, by
        have hy : x + a = y := congrArg Prod.snd h
        have hx : -1 - (y + b) = x := congrArg Prod.fst h
        rw [← hy] at hx
        calc x = -1 - (x + a + b) := hx.symm
             _ = -1 - x - (a + b) := by ring⟩
      invFun := fun ⟨x, h⟩ => ⟨(x, x + a), Prod.ext (by
        change -1 - (x + a + b) = x
        calc -1 - (x + a + b) = -1 - x - (a + b) := by ring
             _ = x := h.symm) rfl⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ => by
        have hy : x + a = y := congrArg Prod.snd h
        exact Subtype.ext (Prod.ext rfl hy)
      right_inv := fun _ => Subtype.ext rfl }
  exact (Fintype.card_congr e).trans (card_reflection_shift_solutions_even n hn (a + b))

private theorem odd_residue_iff (n : ℕ) [NeZero n] (h : 2 ∣ n) (x : ZMod n) :
    Odd x.val ↔ ZMod.castHom h (ZMod 2) x = 1 := by
  calc
    Odd x.val ↔ ((x.val : ℕ) : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.symm
    _ ↔ ZMod.castHom h (ZMod 2) x = 1 := by
      rw [← map_natCast (ZMod.castHom h (ZMod 2)), ZMod.natCast_zmod_val]

private theorem card_fix_shiftedTurn_sq (n : ℕ) [NeZero n] (hn : Even n) (a b : ZMod n) :
    Fintype.card {c // (shiftedTurn n a b ^ 2) c = c} = if Odd (a + b).val then 4 else 0 := by
  let e : {c // (shiftedTurn n a b ^ 2) c = c} ≃
      {x : ZMod n // x = -1 - x - (a + b)} × {y : ZMod n // y = -1 - y - (b - a)} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => by
        rw [shiftedTurn_sq] at h
        exact (⟨x, (congrArg Prod.fst h).symm⟩, ⟨y, (congrArg Prod.snd h).symm⟩)
      invFun := fun ⟨x, y⟩ => ⟨(x.val, y.val), by
        rw [shiftedTurn_sq]
        exact Prod.ext x.prop.symm y.prop.symm⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hd := even_iff_two_dvd.mp hn
  have hp : Odd (b - a).val ↔ Odd (a + b).val := by
    rw [odd_residue_iff n hd, odd_residue_iff n hd, map_sub, map_add, sub_eq_add_neg,
      ZMod.neg_eq_self_mod_two, add_comm (ZMod.castHom hd (ZMod 2) b)]
  rw [Fintype.card_congr e, Fintype.card_prod, card_reflection_shift_solutions_even n hn,
    card_reflection_shift_solutions_even n hn]
  by_cases h : Odd (a + b).val
  · simp [h, hp.mpr h]
  · simp [h, hp]

end EvenTorusQuarterTurn

open EvenTorusQuarterTurn

/-- **Fixed tilings for a single shifted quarter-turn on an even square torus.** For positive
even `n`, shifts `a,b : ZMod n` and a tile permutation `σ` with `σ ^ 4 = 1`, the count is
`|T| ^ (n ^ 2 / 4)` if the canonical representative of `a + b` is even. If it is odd, the
count is `|T| ^ ((n ^ 2 - 4) / 4)` times the square of the number of tiles fixed by `σ` and
the number fixed by `σ ^ 2`. The shift is applied before the turn. -/
public theorem fixedTilingCount_shiftedQuarterTurn_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (hn : Even n) (a b : ZMod n) (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) :
    fixedTilingCount (fun c => cellR n (c.1 + a, c.2 + b)) σ =
      if Odd (a + b).val then
        Fintype.card T ^ ((n ^ 2 - 4) / 4) * tileFixedCount σ 1 ^ 2 * tileFixedCount σ 2
      else Fintype.card T ^ (n ^ 2 / 4) := by
  unfold fixedTilingCount
  change Fintype.card {F : ZMod n × ZMod n → T // ∀ c,
    F (shiftedTurn n a b c) = σ (F c)} = _
  rw [fixed_count_of_order_four _ (shiftedTurn_four n a b) σ hσ,
    card_fix_shiftedTurn n hn, card_fix_shiftedTurn_sq n hn]
  simp only [Fintype.card_prod, ZMod.card, sq n]
  split <;> simp

private theorem sum_shift_parities (n : ℕ) [NeZero n] (hn : Even n) (a : ZMod n) (u v : ℕ) :
    (∑ b : ZMod n, if Odd (a + b).val then u else v) = (n / 2) * (u + v) := by
  let e : ZMod n ≃ ZMod n := Equiv.addLeft a
  have hsum := Fintype.sum_equiv e (fun b => if Odd (a + b).val then u else v)
    (fun b => if Odd b.val then u else v) (fun _ => rfl)
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod n))) (fun b => Odd b.val)
  have hn2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
  simp only [ZMod.card_filter_odd_val n hn, Finset.card_univ, ZMod.card] at h
  have hnot : (Finset.univ.filter fun b : ZMod n => ¬ Odd b.val).card = n / 2 := by omega
  rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_id, Nat.cast_id, ZMod.card_filter_odd_val n hn, hnot, Nat.mul_add]

/-- **Square-torus fixed points of the rotation $r$, even $n$.** Let $n$ be an even positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^4 = 1$. For $k \ge 1$ let $t_k$ be the number of designs in $T$ fixed by $\sigma^k$. Let
$r$ be the cell map $(x, y) \mapsto (-1-y, x)$ of $(\mathbb{Z}/n\mathbb{Z})^2$, and let $S$ be the
sum, over all shifts $v \in (\mathbb{Z}/n\mathbb{Z})^2$, of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r(c + v)) = \sigma(F(c))$ for every cell $c$. Then
$$2S = n^2 \left( |T|^{n^2/4} + |T|^{(n^2-4)/4} \, t_1^2 \, t_2 \right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 39. -/
public theorem squareTorus_r_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hn : Even n) :
    2 * torusShiftSum n n (cellR n) σ =
      n ^ 2 * (Fintype.card T ^ (n ^ 2 / 4) +
        Fintype.card T ^ ((n ^ 2 - 4) / 4) *
          tileFixedCount σ 1 ^ 2 * tileFixedCount σ 2) := by
  rw [torusShiftSum]
  simp_rw [fixedTilingCount_shiftedQuarterTurn_even n hn _ _ σ hσ, sum_shift_parities n hn]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id]
  have he := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
  let u := Fintype.card T ^ ((n ^ 2 - 4) / 4) * tileFixedCount σ 1 ^ 2 * tileFixedCount σ 2
  let v := Fintype.card T ^ (n ^ 2 / 4)
  change 2 * (n * (n / 2 * (u + v))) = n ^ 2 * (v + u)
  calc
    _ = n * (2 * (n / 2)) * (u + v) := by ring
    _ = _ := by rw [he, ← sq, add_comm u v]

/-- **Fixed tilings of the even square torus under a three-quarter turn.** Let $n$ be an even
positive integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with
$\sigma^4 = 1$, and for $k = 1, 2$ write $t_k$ for the number of designs $d \in T$ with
$\sigma^k(d) = d$. Let $S$ be the torus shift sum of the three-quarter-turn cell map
$r^3(x, y) = (y, -1-x)$ on $(\mathbb{Z}/n\mathbb{Z})^2$, that is, the sum over all shifts
$(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r^3(c + (a, b))) = \sigma(F(c))$ for every cell
$c$. Then $2S = n^2 \left(|T|^{n^2/4} + |T|^{(n^2-4)/4} \, t_1^2 \, t_2\right)$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 39. -/
public theorem squareTorus_r3_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hn : Even n) :
    2 * torusShiftSum n n (cellR3 n) σ =
      n ^ 2 * (Fintype.card T ^ (n ^ 2 / 4) +
        Fintype.card T ^ ((n ^ 2 - 4) / 4) *
          tileFixedCount σ 1 ^ 2 * tileFixedCount σ 2) := by
  let e := Equiv.prodComm (ZMod n) (ZMod n)
  have hsum : torusShiftSum n n (cellR3 n) σ = torusShiftSum n n (cellR n) σ := by
    apply torusShiftSum_congr e
    intro v
    exact fixedTilingCount_congr (fixedTilingsCongr e _ _
      (fun c => prodComm_cellR3 n (c + v)) σ)
  rw [hsum]
  exact squareTorus_r_even n σ hσ hn

end MetaMathlibExt
