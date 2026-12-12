/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoubleAscentDescent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Statistics of permutations avoiding 132 and 321

A permutation avoiding $132$ and $321$ either ends with its largest entry, after an avoider of
one entry fewer, or is a rotation $(k, k + 1, \dots, n - 1, 0, 1, \dots, k - 1)$ with
$1 \le k \le n - 1$. Both generating functions below follow this decomposition.

* `ascDesGF_132_321`: the joint generating function of ascents and descents.
* `classicalStatGF`, `classicalStatGF_132_321`: the joint generating function of ten classical
  statistics over the avoiders of a pair of patterns of length three, and its closed form for
  the pair $132$, $321$. Appending the largest entry adds one ascent, one left-to-right maximum
  and one right-to-left minimum, resets the right-to-left maxima to one, and adds a double
  ascent or a valley according to the last two entries. The statistics of a rotation are
  explicit, and the rotations enter through products of three geometric series in
  $ptxy$, $puxy$ and $ptuxy$.
-/

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

public section

/-- **Generating function of ten classical statistics over a pair of patterns.** For
permutations $\tau$ and $\rho$ of $\{0, 1, 2\}$, let $S_n(\tau, \rho)$ be the set of permutations
of $\{0, 1, \dots, n-1\}$ that contain neither $\tau$ nor $\rho$ as a classical pattern. The
generating function $F_{(\tau, \rho)}$ is the formal power series
$$F_{(\tau, \rho)} = \sum_{n \ge 0} \sum_{\sigma \in S_n(\tau, \rho)} x^n
p^{\mathrm{asc}(\sigma)} q^{\mathrm{des}(\sigma)} u^{\mathrm{lrmax}(\sigma)}
v^{\mathrm{rlmax}(\sigma)} s^{\mathrm{lrmin}(\sigma)} t^{\mathrm{rlmin}(\sigma)}
y^{\mathrm{dasc}(\sigma)} z^{\mathrm{ddes}(\sigma)} \ell^{\mathrm{pk}(\sigma)}
m^{\mathrm{vl}(\sigma)}$$
in $x$ with coefficients in the polynomial ring $\mathbb{Q}[p, q, u, v, s, t, y, z, \ell, m]$.
Here $\mathrm{asc}$ and $\mathrm{des}$ count ascents and descents, $\mathrm{lrmax}$ and
$\mathrm{rlmax}$ left-to-right and right-to-left maxima, $\mathrm{lrmin}$ and $\mathrm{rlmin}$
left-to-right and right-to-left minima, $\mathrm{dasc}$ and $\mathrm{ddes}$ double ascents and
double descents, and $\mathrm{pk}$ and $\mathrm{vl}$ peaks and valleys. The empty permutation
($n = 0$) contributes the constant term $1$.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Section 1
(the g.f. `F_(τ,ρ)`). -/
@[expose] public noncomputable def classicalStatGF (τ ρ : Equiv.Perm (Fin 3)) :
    PowerSeries (MvPolynomial (Fin 10) ℚ) :=
  PowerSeries.mk fun n => ∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    ¬ HasPattern σ τ ∧ ¬ HasPattern σ ρ),
      MvPolynomial.X 0 ^ permAscents σ * MvPolynomial.X 1 ^ permDescents σ *
        MvPolynomial.X 2 ^ permLeftToRightMaxCount σ *
        MvPolynomial.X 3 ^ permRightToLeftMaxCount σ *
        MvPolynomial.X 4 ^ permLeftToRightMinCount σ *
        MvPolynomial.X 5 ^ permRightToLeftMinCount σ *
        MvPolynomial.X 6 ^ permDoubleAscents σ * MvPolynomial.X 7 ^ permDoubleDescents σ *
        MvPolynomial.X 8 ^ permPeaks σ * MvPolynomial.X 9 ^ permValleys σ

end

namespace ascDesGF_132_321

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

-- If the last two entries of a triple form a descent, the first must lie between them.
private def Good {n : ℕ} (σ : Perm n) : Prop :=
  ∀ i j k, i < j → j < k → σ k < σ j → σ k < σ i ∧ σ i < σ j

private instance instDecidableGood {n : ℕ} (σ : Perm n) : Decidable (Good σ) := by
  unfold Good
  infer_instance

private theorem good_iff {n : ℕ} (σ : Perm n) :
    Good σ ↔ ¬ HasPattern σ (pattern3 ![0, 2, 1]) ∧ ¬ HasPattern σ (pattern3 ![2, 1, 0]) := by
  constructor
  · intro h
    constructor
    · rintro ⟨e, he, hv⟩
      have hkj := (hv 2 1).2 (by decide)
      have hik := (hv 0 2).2 (by decide)
      exact (h _ _ _ (he 0 1 (by decide)) (he 1 2 (by decide)) hkj).1.asymm hik
    · rintro ⟨e, he, hv⟩
      have hkj := (hv 2 1).2 (by decide)
      have hji := (hv 1 0).2 (by decide)
      exact (h _ _ _ (he 0 1 (by decide)) (he 1 2 (by decide)) hkj).2.asymm hji
  · rintro ⟨h132, h321⟩ i j k hij hjk hkj
    have he : StrictMono (![i, j, k] : Fin 3 → Fin n) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro a
      fin_cases a <;> assumption
    constructor
    · by_contra! h
      have hik := lt_of_le_of_ne h (σ.injective.ne (hij.trans hjk).ne)
      apply h132
      refine ⟨![i, j, k], fun _ _ hlt => he hlt, ?_⟩
      intro a b
      fin_cases a <;> fin_cases b <;> simp [pattern3, hkj, hik, hik.trans hkj,
        hkj.not_gt, hik.not_gt, (hik.trans hkj).not_gt]
    · by_contra! h
      have hji := lt_of_le_of_ne h (σ.injective.ne hij.ne')
      apply h321
      refine ⟨![i, j, k], fun _ _ hlt => he hlt, ?_⟩
      intro a b
      fin_cases a <;> fin_cases b <;> simp [pattern3, hkj, hji, hkj.trans hji,
        hkj.not_gt, hji.not_gt, (hkj.trans hji).not_gt]

private def appendMax {n : ℕ} (σ : Perm n) : Perm (n + 1) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin 1))).trans finSumFinEquiv)

@[simp] private theorem appendMax_last {n : ℕ} (σ : Perm n) :
    appendMax σ (Fin.last n) = Fin.last n := by
  unfold appendMax
  rw [Equiv.trans_apply, finSumFinEquiv_symm_last]
  rfl

@[simp] private theorem appendMax_castSucc {n : ℕ} (σ : Perm n) (i : Fin n) :
    appendMax σ i.castSucc = (σ i).castSucc := by
  unfold appendMax
  rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_castSucc]
  rfl

private theorem good_appendMax {n : ℕ} (σ : Perm n) : Good (appendMax σ) ↔ Good σ := by
  constructor
  · intro h i j k hij hjk hkj
    simpa using h i.castSucc j.castSucc k.castSucc (by simpa) (by simpa) (by simpa)
  · intro h i j k hij hjk hkj
    have lift {a : Fin (n + 1)} (ha : a < Fin.last n) :
        ∃ b : Fin n, b.castSucc = a := ⟨a.castLT ha, rfl⟩
    have hk : k < Fin.last n := by
      refine lt_of_le_of_ne (Fin.le_last _) ?_
      rintro rfl
      exact (Fin.le_last _).not_gt (by simpa using hkj)
    obtain ⟨k, rfl⟩ := lift hk
    obtain ⟨j, rfl⟩ := lift (hjk.trans hk)
    obtain ⟨i, rfl⟩ := lift (hij.trans (hjk.trans hk))
    simpa using h i j k (by simpa using hij) (by simpa using hjk) (by simpa using hkj)

private theorem exists_appendMax {n : ℕ} (σ : Perm (n + 1))
    (hσ : σ (Fin.last n) = Fin.last n) : ∃ τ : Perm n, appendMax τ = σ := by
  have restrict (τ : Perm (n + 1)) (hτ : τ (Fin.last n) = Fin.last n) (i : Fin n) :
      (τ i.castSucc).val < n := by
    have hne : τ i.castSucc ≠ Fin.last n := by
      rw [← hτ]
      exact τ.injective.ne (Fin.castSucc_ne_last i)
    exact Fin.lt_last_iff_ne_last.mpr hne
  let τ : Perm n :=
    { toFun := fun i => (σ i.castSucc).castLT (restrict σ hσ i)
      invFun := fun i => (σ.symm i.castSucc).castLT (restrict σ.symm
        (σ.symm_apply_eq.mpr hσ.symm) i)
      left_inv := fun i =>
        Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) (σ.symm_apply_apply i.castSucc))
      right_inv := fun i =>
        Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) (σ.apply_symm_apply i.castSucc)) }
  refine ⟨τ, Equiv.ext fun i => ?_⟩
  induction i using Fin.lastCases with
  | last => simpa using hσ.symm
  | cast i => rw [appendMax_castSucc]; rfl

private theorem appendMax_injective {n : ℕ} : Function.Injective (@appendMax n) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  simpa using Equiv.congr_fun h i.castSucc

-- This cyclic shift puts the maximum at `m`.
private def rotate {n : ℕ} (m : Fin n) : Perm (n + 1) :=
  Equiv.addRight (⟨n - m.val, by omega⟩ : Fin (n + 1))

private theorem rotate_val {n : ℕ} (m : Fin n) (i : Fin (n + 1)) :
    (rotate m i).val = if i.val ≤ m.val then i.val + (n - m.val) else i.val - (m.val + 1) := by
  change (i.val + (n - m.val)) % (n + 1) = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega : n + 1 ≤ i.val + (n - m.val)),
      Nat.mod_eq_of_lt (by omega)]
    omega

private theorem rotate_max {n : ℕ} (m : Fin n) :
    rotate m m.castSucc = Fin.last n := by
  apply Fin.ext
  rw [rotate_val]
  simp only [Fin.val_castSucc, le_refl, ite_true, Fin.val_last]
  omega

private theorem rotate_inversion {n : ℕ} (m : Fin n) {i j : Fin (n + 1)} (hij : i < j) :
    rotate m j < rotate m i ↔ i ≤ m.castSucc ∧ m.castSucc < j := by
  simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, rotate_val] at hij ⊢
  split_ifs <;> omega

private theorem good_rotate {n : ℕ} (m : Fin n) : Good (rotate m) := by
  intro i j k hij hjk hkj
  obtain ⟨hjm, hmk⟩ := (rotate_inversion m hjk).mp hkj
  exact ⟨(rotate_inversion m (hij.trans hjk)).mpr ⟨hij.le.trans hjm, hmk⟩,
    lt_of_not_ge fun h => ((rotate_inversion m hij).mp
      (lt_of_le_of_ne h ((rotate m).injective.ne hij.ne'))).2.not_ge hjm⟩

-- An interior maximum separates two increasing blocks, with every prefix value larger.
private theorem inversion_of_good {n : ℕ} {σ : Perm (n + 1)} (hσ : Good σ)
    {m : Fin n} (hm : σ m.castSucc = Fin.last n) {i j : Fin (n + 1)} (hij : i < j) :
    σ j < σ i ↔ i ≤ m.castSucc ∧ m.castSucc < j := by
  have hmax {k : Fin (n + 1)} (hk : k ≠ m.castSucc) : σ k < σ m.castSucc := by
    rw [hm]
    exact lt_of_le_of_ne (Fin.le_last _) (hm ▸ σ.injective.ne hk)
  have hsep {i j : Fin (n + 1)} (hi : i ≤ m.castSucc) (hj : m.castSucc < j) :
      σ j < σ i := by
    rcases hi.lt_or_eq with hi | rfl
    · exact (hσ i m.castSucc j hi hj (hmax hj.ne')).1
    · exact hmax hj.ne'
  refine ⟨fun h => ?_, fun ⟨hi, hj⟩ => hsep hi hj⟩
  have hi : i ≤ m.castSucc := by
    by_contra! hmi
    exact (hσ m.castSucc i j hmi hij h).2.not_ge (hmax hmi.ne').le
  refine ⟨hi, lt_of_not_ge fun hj => ?_⟩
  have hmLast := Fin.castSucc_lt_last m
  have hlast := hsep hj hmLast
  exact (hσ i j (Fin.last n) hij (hj.trans_lt hmLast) hlast).2.not_ge h.le

private theorem eq_rotate {n : ℕ} {σ : Perm (n + 1)} (hσ : Good σ)
    {m : Fin n} (hm : σ m.castSucc = Fin.last n) : σ = rotate m := by
  have hmono : StrictMono fun x => σ ((rotate m).symm x) := by
    intro x y hxy
    obtain ⟨i, rfl⟩ := (rotate m).surjective x
    obtain ⟨j, rfl⟩ := (rotate m).surjective y
    simp only [Equiv.symm_apply_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · apply lt_of_not_ge
      intro h
      have hinv := lt_of_le_of_ne h (σ.injective.ne hij.ne')
      exact ((rotate_inversion m hij).mpr
        ((inversion_of_good hσ hm hij).mp hinv)).asymm hxy
    · exact (lt_irrefl _ hxy).elim
    · exact (inversion_of_good hσ hm hji).mpr ((rotate_inversion m hji).mp hxy)
  apply Equiv.ext
  intro i
  simpa using hmono.apply_eq (x := rotate m i)

private theorem card_adjacent {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop)
    [DecidableRel r] :
    (Finset.univ.filter fun i : Fin (n + 1) =>
      ∃ h : i.val + 1 < n + 1, r i ⟨i.val + 1, h⟩).card =
      ∑ i : Fin n, if r i.castSucc i.succ then 1 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc]
  simp
  rfl

private theorem ascents_eq_sum {n : ℕ} (σ : Perm (n + 1)) :
    permAscents σ = ∑ i : Fin n, if σ i.castSucc < σ i.succ then 1 else 0 :=
  card_adjacent (fun i j => σ i < σ j)

private theorem descents_eq_sum {n : ℕ} (σ : Perm (n + 1)) :
    permDescents σ = ∑ i : Fin n, if σ i.succ < σ i.castSucc then 1 else 0 :=
  card_adjacent (fun i j => σ j < σ i)

private theorem ascents_appendMax {n : ℕ} (σ : Perm (n + 1)) :
    permAscents (appendMax σ) = permAscents σ + 1 := by
  simp only [ascents_eq_sum]
  rw [Fin.sum_univ_castSucc]
  simp [-Fin.castSucc_succ, Fin.succ_castSucc]

private theorem descents_appendMax {n : ℕ} (σ : Perm (n + 1)) :
    permDescents (appendMax σ) = permDescents σ := by
  simp only [descents_eq_sum]
  rw [Fin.sum_univ_castSucc]
  simp [-Fin.castSucc_succ, Fin.succ_castSucc, (Fin.le_last _).not_gt]

private theorem rotate_adjacent_descent {n : ℕ} (m i : Fin n) :
    rotate m i.succ < rotate m i.castSucc ↔ i = m := by
  rw [rotate_inversion m (Fin.castSucc_lt_succ (i := i))]
  simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  omega

private theorem descents_rotate {n : ℕ} (m : Fin (n + 1)) :
    permDescents (rotate m) = 1 := by
  simp [descents_eq_sum, rotate_adjacent_descent]

private theorem ascents_rotate {n : ℕ} (m : Fin (n + 1)) :
    permAscents (rotate m) = n := by
  have hass (i : Fin (n + 1)) : rotate m i.castSucc < rotate m i.succ ↔ i ≠ m := by
    rw [Ne, ← rotate_adjacent_descent]
    exact ⟨fun h => h.not_gt, fun h =>
      lt_of_le_of_ne (le_of_not_gt h) ((rotate m).injective.ne (Fin.castSucc_lt_succ (i := i)).ne)⟩
  have hs : permAscents (rotate m) + permDescents (rotate m) = n + 1 := by
    rw [ascents_eq_sum, descents_eq_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin (n + 1), (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = m <;> simp [hass, rotate_adjacent_descent, h]
      _ = _ := by simp
  rw [descents_rotate] at hs
  omega

private noncomputable def avoiderEquiv (n : ℕ) :
    ({σ : Perm (n + 1) // Good σ} ⊕ Fin (n + 1)) ≃ {σ : Perm (n + 2) // Good σ} := by
  let f : ({σ : Perm (n + 1) // Good σ} ⊕ Fin (n + 1)) → {σ : Perm (n + 2) // Good σ} :=
    Sum.elim (fun σ => ⟨appendMax σ.val, (good_appendMax σ.val).mpr σ.property⟩)
      (fun m => ⟨rotate m, good_rotate m⟩)
  have append_ne_rotate (σ : Perm (n + 1)) (m : Fin (n + 1)) : appendMax σ ≠ rotate m := by
    intro h
    have hmax : rotate m (Fin.last (n + 1)) = Fin.last (n + 1) := by rw [← h, appendMax_last]
    exact Fin.castSucc_ne_last m ((rotate m).injective ((rotate_max m).trans hmax.symm))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    have he := congrArg Subtype.val h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subtype.ext (appendMax_injective he))
    · exact (append_ne_rotate a.val b he).elim
    · exact (append_ne_rotate b.val a he.symm).elim
    · apply congrArg Sum.inr
      apply Fin.castSucc_inj.mp
      change rotate a = rotate b at he
      apply (rotate b).injective
      rw [rotate_max, ← he, rotate_max]
  · intro σ
    by_cases h : σ.val (Fin.last (n + 1)) = Fin.last (n + 1)
    · obtain ⟨τ, hτ⟩ := exists_appendMax σ.val h
      exact ⟨Sum.inl ⟨τ, (good_appendMax τ).mp (hτ ▸ σ.property)⟩, Subtype.ext hτ⟩
    · have hm : (σ.val.symm (Fin.last (n + 1))).val < n + 1 :=
        Fin.lt_last_iff_ne_last.mpr fun he => h (σ.val.symm_apply_eq.mp he).symm
      let m : Fin (n + 1) := (σ.val.symm (Fin.last (n + 1))).castLT hm
      exact ⟨Sum.inr m, Subtype.ext (eq_rotate σ.property (σ.val.apply_symm_apply _)).symm⟩

private abbrev R := MvPolynomial (Fin 2) ℚ
private noncomputable abbrev P : R := MvPolynomial.X 0
private noncomputable abbrev Q : R := MvPolynomial.X 1

private noncomputable def weight {n : ℕ} (σ : Perm n) : R :=
  P ^ permAscents σ * Q ^ permDescents σ

private noncomputable def total (n : ℕ) : R := by
  classical exact ∑ σ : {σ : Perm n // Good σ}, weight σ.val

private theorem total_succ_succ (n : ℕ) :
    total (n + 2) = P * total (n + 1) + (n + 1 : R) * P ^ n * Q := by
  classical
  unfold total
  rw [← (avoiderEquiv n).sum_comp, Fintype.sum_sum_type]
  change (∑ σ : {σ : Perm (n + 1) // Good σ}, weight (appendMax σ.val)) +
      (∑ m : Fin (n + 1), weight (rotate m)) = _
  simp only [weight, ascents_appendMax, descents_appendMax, ascents_rotate, descents_rotate,
    pow_succ]
  rw [Finset.mul_sum]
  have hmul (σ : Perm (n + 1)) :
      P ^ permAscents σ * P * Q ^ permDescents σ =
        P * (P ^ permAscents σ * Q ^ permDescents σ) := by ring
  simp [hmul, mul_assoc]

private theorem total_eq_filtered (n : ℕ) :
    total n = ∑ σ ∈ (Finset.univ.filter fun σ : Perm n => Good σ), weight σ := by
  classical
  exact (Finset.sum_subtype _ (fun σ => by simp) weight).symm

private theorem total_small {n : ℕ} (hn : n ≤ 1) : total n = 1 := by
  classical
  have hgood (σ : Perm n) : Good σ := by
    intro i j k hij hjk
    have := k.isLt
    change i.val < j.val at hij
    change j.val < k.val at hjk
    omega
  have hnext (i : Fin n) : ¬ i.val + 1 < n := by omega
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  rw [total_eq_filtered]
  simp [hgood, weight, permAscents, permDescents, hnext]

open PowerSeries

private noncomputable abbrev G := ascDesGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0])

private theorem coeff_G (n : ℕ) : coeff n G = total n := by
  classical
  rw [total_eq_filtered]
  simp only [G, ascDesGF, coeff_mk, weight, good_iff]

private noncomputable def positiveLengths : PowerSeries R := mk fun n => total (n + 1)
private noncomputable def geometric : PowerSeries R := mk fun n => P ^ n
private noncomputable def weightedGeometric : PowerSeries R := mk fun n => (n + 1 : R) * P ^ n

private theorem series_eq : G = 1 + X * positiveLengths := by
  apply PowerSeries.ext
  intro n
  rw [coeff_G]
  cases n <;> simp [positiveLengths, coeff_one, total_small]

/-- If `f` and `g` have the same constant coefficient and
`coeff (n + 1) f = P * coeff n f + coeff (n + 1) g` for every `n`,
then `(1 - X * C P) * f = g`. -/
private theorem mul_one_sub_X_mul_C_eq {f g : PowerSeries R} (h0 : coeff 0 f = coeff 0 g)
    (hsucc : ∀ n, coeff (n + 1) f = P * coeff n f + coeff (n + 1) g) :
    (1 - X * C P) * f = g := by
  have h : f = g + X * (C P * f) := by
    ext n
    cases n <;> simp [h0, hsucc, coeff_succ_X_mul, coeff_C_mul, add_comm]
  linear_combination h

private theorem positiveLengths_rec :
    (1 - X * C P) * positiveLengths = 1 + X * C Q * weightedGeometric := by
  refine mul_one_sub_X_mul_C_eq (by simp [positiveLengths, total_small]) fun n => ?_
  simp [positiveLengths, weightedGeometric, coeff_one, mul_assoc, total_succ_succ]
  ring

private theorem weightedGeometric_rec : (1 - X * C P) * weightedGeometric = geometric := by
  refine mul_one_sub_X_mul_C_eq (by simp [weightedGeometric, geometric]) fun n => ?_
  simp [weightedGeometric, geometric]
  ring

private theorem geometric_rec : (1 - X * C P) * geometric = 1 := by
  refine mul_one_sub_X_mul_C_eq (by simp [geometric]) fun n => ?_
  simp [geometric, coeff_one, pow_succ, mul_comm]


/-! ### Ten statistics -/

private abbrev R10 := MvPolynomial (Fin 10) ℚ

private noncomputable def W {n : ℕ} (σ : Perm n) : R10 :=
  MvPolynomial.X 0 ^ permAscents σ * MvPolynomial.X 1 ^ permDescents σ *
    MvPolynomial.X 2 ^ permLeftToRightMaxCount σ *
    MvPolynomial.X 3 ^ permRightToLeftMaxCount σ *
    MvPolynomial.X 4 ^ permLeftToRightMinCount σ *
    MvPolynomial.X 5 ^ permRightToLeftMinCount σ *
    MvPolynomial.X 6 ^ permDoubleAscents σ * MvPolynomial.X 7 ^ permDoubleDescents σ *
    MvPolynomial.X 8 ^ permPeaks σ * MvPolynomial.X 9 ^ permValleys σ

private theorem card_filter_fin (N : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (Finset.univ.filter fun i : Fin N => q i.val).card = ((Finset.range N).filter q).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if q i then 1 else 0) N

private theorem appendMax_val {n : ℕ} (σ : Perm n) (k : Fin (n + 1)) :
    (appendMax σ k).val = if h : k.val < n then (σ ⟨k.val, h⟩).val else n := by
  induction k using Fin.lastCases with
  | last => simp
  | cast i => simp [i.isLt]

private theorem not_last_lt_castSucc {n : ℕ} (i : Fin n) : ¬ Fin.last n < i.castSucc :=
  (Fin.castSucc_lt_last i).asymm

private theorem lrmax_appendMax {n : ℕ} (σ : Perm n) :
    permLeftToRightMaxCount (appendMax σ) = permLeftToRightMaxCount σ + 1 := by
  unfold permLeftToRightMaxCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.forall_fin_succ', not_last_lt_castSucc, Fin.castSucc_lt_last]

private theorem rlmax_appendMax {n : ℕ} (σ : Perm n) :
    permRightToLeftMaxCount (appendMax σ) = 1 := by
  unfold permRightToLeftMaxCount
  rw [Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.forall_fin_succ', not_last_lt_castSucc, Fin.castSucc_lt_last]

private theorem lrmin_appendMax {n : ℕ} (σ : Perm (n + 1)) :
    permLeftToRightMinCount (appendMax σ) = permLeftToRightMinCount σ := by
  unfold permLeftToRightMinCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.forall_fin_succ', not_last_lt_castSucc, Fin.castSucc_lt_last]

private theorem rlmin_appendMax {n : ℕ} (σ : Perm n) :
    permRightToLeftMinCount (appendMax σ) = permRightToLeftMinCount σ + 1 := by
  unfold permRightToLeftMinCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.forall_fin_succ', not_last_lt_castSucc, Fin.castSucc_lt_last]


private def tripleCount {N : ℕ} (τ : Perm N) (Q : ℕ → ℕ → ℕ → Prop)
    [∀ a b c, Decidable (Q a b c)] : ℕ :=
  (Finset.univ.filter fun i : Fin N => ∃ h : i.val + 2 < N,
    Q (τ i).val (τ ⟨i.val + 1, by omega⟩).val (τ ⟨i.val + 2, h⟩).val).card

private theorem tripleCount_appendMax {n : ℕ} (σ : Perm (n + 2)) (Q : ℕ → ℕ → ℕ → Prop)
    [∀ a b c, Decidable (Q a b c)] :
    tripleCount (appendMax σ) Q = tripleCount σ Q +
      if Q (σ ⟨n, by omega⟩).val (σ ⟨n + 1, by omega⟩).val (n + 2) then 1 else 0 := by
  unfold tripleCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last (n + 2)).val + 2 < n + 3) := by simp
  simp only [hlast]
  have key : ∀ i : Fin (n + 2),
      (if ∃ h : (Fin.castSucc i).val + 2 < n + 3, Q (appendMax σ i.castSucc).val
          (appendMax σ ⟨i.castSucc.val + 1, by omega⟩).val
          (appendMax σ ⟨i.castSucc.val + 2, h⟩).val then 1 else 0) =
      (if ∃ h : i.val + 2 < n + 2, Q (σ i).val (σ ⟨i.val + 1, by omega⟩).val
          (σ ⟨i.val + 2, h⟩).val then 1 else 0) +
      (if i = ⟨n, by omega⟩ then
        (if Q (σ ⟨n, by omega⟩).val (σ ⟨n + 1, by omega⟩).val (n + 2) then 1 else 0) else 0) := by
    intro i
    simp only [appendMax_val, Fin.val_castSucc]
    rcases Nat.lt_or_ge (i.val + 2) (n + 2) with h | h
    · have hne : i ≠ ⟨n, by omega⟩ := fun e => by rw [e] at h; simp at h
      have h1 : i.val + 1 < n + 2 := by omega
      simp [h, hne, h1, i.isLt, show i.val + 2 < n + 3 by omega]
    · rcases Nat.lt_or_ge (i.val + 2) (n + 3) with h' | h'
      · rcases i with ⟨iv, hiv⟩
        obtain rfl : iv = n := by simp at h h'; omega
        simp
      · have hne : i ≠ ⟨n, by omega⟩ := fun e => by rw [e] at h'; simp at h'
        simp [hne, show ¬ i.val + 2 < n + 3 by omega, show ¬ i.val + 2 < n + 2 by omega]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private theorem peaks_eq_tripleCount {N : ℕ} (τ : Perm N) :
    permPeaks τ = tripleCount τ (fun a b c => a < b ∧ c < b) := by
  unfold permPeaks tripleCount IsPeakAt
  simp only [Fin.lt_def]

private theorem valleys_eq_tripleCount {N : ℕ} (τ : Perm N) :
    permValleys τ = tripleCount τ (fun a b c => b < a ∧ b < c) := by
  unfold permValleys tripleCount IsValleyAt
  simp only [Fin.lt_def]

private theorem ddes_eq_tripleCount {N : ℕ} (τ : Perm N) :
    permDoubleDescents τ = tripleCount τ (fun a b c => b < a ∧ c < b) := by
  unfold permDoubleDescents tripleCount IsDoubleDescentAt
  simp only [Fin.lt_def]

private theorem peaks_appendMax {n : ℕ} (σ : Perm (n + 2)) :
    permPeaks (appendMax σ) = permPeaks σ := by
  rw [peaks_eq_tripleCount, peaks_eq_tripleCount, tripleCount_appendMax]
  have := (σ ⟨n + 1, by omega⟩).isLt
  simp only [add_eq_left, ite_eq_right_iff]
  omega

private theorem ddes_appendMax {n : ℕ} (σ : Perm (n + 2)) :
    permDoubleDescents (appendMax σ) = permDoubleDescents σ := by
  rw [ddes_eq_tripleCount, ddes_eq_tripleCount, tripleCount_appendMax]
  have := (σ ⟨n + 1, by omega⟩).isLt
  simp only [add_eq_left, ite_eq_right_iff]
  omega

private theorem valleys_appendMax {n : ℕ} (σ : Perm (n + 2)) :
    permValleys (appendMax σ) = permValleys σ +
      if σ ⟨n + 1, by omega⟩ < σ ⟨n, by omega⟩ then 1 else 0 := by
  rw [valleys_eq_tripleCount, valleys_eq_tripleCount, tripleCount_appendMax]
  have := (σ ⟨n + 1, by omega⟩).isLt
  congr 1
  simp only [Fin.lt_def]
  split_ifs <;> omega

private theorem dasc_appendMax {n : ℕ} (σ : Perm (n + 2)) :
    permDoubleAscents (appendMax σ) = permDoubleAscents σ +
      if σ ⟨n, by omega⟩ < σ ⟨n + 1, by omega⟩ then 1 else 0 := by
  have h1 := permDoubleAscents_add_permDoubleDescents_add_permPeaks_add_permValleys σ
  have h2 := permDoubleAscents_add_permDoubleDescents_add_permPeaks_add_permValleys
    (appendMax σ)
  rw [peaks_appendMax, ddes_appendMax, valleys_appendMax] at h2
  have hne : σ ⟨n, by omega⟩ ≠ σ ⟨n + 1, by omega⟩ := fun e => by
    have := congrArg Fin.val (σ.injective e); simp at this
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [h, h.asymm, ite_true, ite_false] at h2 ⊢
    omega
  · simp only [h, h.asymm, ite_true, ite_false] at h2 ⊢
    omega


private theorem rotate_val' {n : ℕ} (m : Fin (n + 1)) (i : Fin (n + 2)) :
    (rotate m i).val =
      if i.val ≤ m.val then i.val + (n + 1 - m.val) else i.val - (m.val + 1) :=
  rotate_val m i

private theorem lrmax_rotate {n : ℕ} (m : Fin (n + 1)) :
    permLeftToRightMaxCount (rotate m) = m.val + 1 := by
  unfold permLeftToRightMaxCount
  have key : ∀ i : Fin (n + 2),
      (∀ j : Fin (n + 2), j < i → rotate m j < rotate m i) ↔ i.val ≤ m.val := by
    intro i
    constructor
    · intro h
      by_contra hc
      have h0 := h ⟨0, by omega⟩ (Fin.lt_def.mpr (show 0 < i.val by omega))
      rw [Fin.lt_def, rotate_val', rotate_val'] at h0
      dsimp only at h0
      split_ifs at h0 <;> omega
    · intro hi j hj
      rw [Fin.lt_def] at hj
      rw [Fin.lt_def, rotate_val', rotate_val']
      split_ifs <;> omega
  rw [Finset.filter_congr fun i _ => key i, card_filter_fin (n + 2) (· ≤ m.val)]
  have : (Finset.range (n + 2)).filter (· ≤ m.val) = Finset.range (m.val + 1) := by
    ext k; simp; omega
  rw [this, Finset.card_range]

private theorem rlmax_rotate {n : ℕ} (m : Fin (n + 1)) :
    permRightToLeftMaxCount (rotate m) = 2 := by
  unfold permRightToLeftMaxCount
  have key : ∀ i : Fin (n + 2),
      (∀ j : Fin (n + 2), i < j → rotate m j < rotate m i) ↔
        (i.val = m.val ∨ i.val = n + 1) := by
    intro i
    constructor
    · intro h
      by_contra hc
      push Not at hc
      rcases Nat.lt_or_gt_of_ne hc.1 with hlt | hgt
      · have h0 := h ⟨m.val, by omega⟩ (Fin.lt_def.mpr (show i.val < m.val by omega))
        rw [Fin.lt_def, rotate_val', rotate_val'] at h0
        dsimp only at h0
        split_ifs at h0 <;> omega
      · have h0 := h ⟨n + 1, by omega⟩ (Fin.lt_def.mpr (show i.val < n + 1 by omega))
        rw [Fin.lt_def, rotate_val', rotate_val'] at h0
        dsimp only at h0
        split_ifs at h0 <;> omega
    · intro hi j hj
      rw [Fin.lt_def] at hj
      rw [Fin.lt_def, rotate_val', rotate_val']
      split_ifs <;> omega
  rw [Finset.filter_congr fun i _ => key i,
    card_filter_fin (n + 2) (fun k => k = m.val ∨ k = n + 1)]
  have : (Finset.range (n + 2)).filter (fun k => k = m.val ∨ k = n + 1) =
      {m.val, n + 1} := by
    ext k; simp; omega
  rw [this, Finset.card_pair (by omega)]

private theorem lrmin_rotate {n : ℕ} (m : Fin (n + 1)) :
    permLeftToRightMinCount (rotate m) = 2 := by
  unfold permLeftToRightMinCount
  have key : ∀ i : Fin (n + 2),
      (∀ j : Fin (n + 2), j < i → rotate m i < rotate m j) ↔
        (i.val = 0 ∨ i.val = m.val + 1) := by
    intro i
    constructor
    · intro h
      by_contra hc
      push Not at hc
      rcases Nat.lt_or_ge m.val i.val with hlt | hge
      · have h0 := h ⟨m.val + 1, by omega⟩ (Fin.lt_def.mpr (show m.val + 1 < i.val by omega))
        rw [Fin.lt_def, rotate_val', rotate_val'] at h0
        dsimp only at h0
        split_ifs at h0 <;> omega
      · have h0 := h ⟨0, by omega⟩ (Fin.lt_def.mpr (show 0 < i.val by omega))
        rw [Fin.lt_def, rotate_val', rotate_val'] at h0
        dsimp only at h0
        split_ifs at h0 <;> omega
    · intro hi j hj
      rw [Fin.lt_def] at hj
      rw [Fin.lt_def, rotate_val', rotate_val']
      split_ifs <;> omega
  rw [Finset.filter_congr fun i _ => key i,
    card_filter_fin (n + 2) (fun k => k = 0 ∨ k = m.val + 1)]
  have : (Finset.range (n + 2)).filter (fun k => k = 0 ∨ k = m.val + 1) =
      {0, m.val + 1} := by
    ext k; simp; omega
  rw [this, Finset.card_pair (by omega)]

private theorem rlmin_rotate {n : ℕ} (m : Fin (n + 1)) :
    permRightToLeftMinCount (rotate m) = n + 1 - m.val := by
  unfold permRightToLeftMinCount
  have key : ∀ i : Fin (n + 2),
      (∀ j : Fin (n + 2), i < j → rotate m i < rotate m j) ↔ m.val < i.val := by
    intro i
    constructor
    · intro h
      by_contra hc
      have h0 := h ⟨m.val + 1, by omega⟩ (Fin.lt_def.mpr (show i.val < m.val + 1 by omega))
      rw [Fin.lt_def, rotate_val', rotate_val'] at h0
      dsimp only at h0
      split_ifs at h0 <;> omega
    · intro hi j hj
      rw [Fin.lt_def] at hj
      rw [Fin.lt_def, rotate_val', rotate_val']
      split_ifs <;> omega
  rw [Finset.filter_congr fun i _ => key i, card_filter_fin (n + 2) (fun k => m.val < k)]
  have : (Finset.range (n + 2)).filter (fun k => m.val < k) = Finset.Ico (m.val + 1) (n + 2) := by
    ext k; simp; omega
  rw [this, Nat.card_Ico]
  omega

private theorem triple_rotate {n : ℕ} (m : Fin (n + 1)) (Q : ℕ → ℕ → ℕ → Prop)
    [∀ a b c, Decidable (Q a b c)] (q : ℕ → Prop) [DecidablePred q]
    (hq : ∀ i : ℕ, ∀ _h : i + 2 < n + 2,
      Q (if i ≤ m.val then i + (n + 1 - m.val) else i - (m.val + 1))
        (if i + 1 ≤ m.val then i + 1 + (n + 1 - m.val) else i + 1 - (m.val + 1))
        (if i + 2 ≤ m.val then i + 2 + (n + 1 - m.val) else i + 2 - (m.val + 1)) ↔ q i)
    (hq' : ∀ i, q i → i + 2 < n + 2) :
    tripleCount (rotate m) Q = ((Finset.range (n + 2)).filter q).card := by
  unfold tripleCount
  rw [← card_filter_fin (n + 2) q]
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [rotate_val']
  constructor
  · rintro ⟨h, hQ⟩
    exact (hq i.val h).mp hQ
  · intro hi
    exact ⟨hq' _ hi, (hq i.val (hq' _ hi)).mpr hi⟩

private theorem peaks_rotate {n : ℕ} (m : Fin (n + 1)) :
    permPeaks (rotate m) = if m.val = 0 then 0 else 1 := by
  rw [peaks_eq_tripleCount, triple_rotate m _ (fun i => i + 1 = m.val)
    (fun i _ => by split_ifs <;> omega) (fun i hi => by omega)]
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; omega
  · rw [Finset.card_eq_one]
    exact ⟨m.val - 1, by ext k; simp; omega⟩

private theorem valleys_rotate {n : ℕ} (m : Fin (n + 1)) :
    permValleys (rotate m) = if m.val < n then 1 else 0 := by
  rw [valleys_eq_tripleCount, triple_rotate m _ (fun i => i = m.val ∧ m.val < n)
    (fun i _ => by split_ifs <;> omega) (fun i hi => by omega)]
  split_ifs with h
  · rw [Finset.card_eq_one]
    exact ⟨m.val, by ext k; simp; omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; omega

private theorem ddes_rotate {n : ℕ} (m : Fin (n + 1)) :
    permDoubleDescents (rotate m) = 0 := by
  rw [ddes_eq_tripleCount, triple_rotate m _ (fun _ => False)
    (fun i _ => by
      simp only [iff_false, not_and, not_lt]
      intro h1
      split_ifs at h1 ⊢ <;> omega) (fun i hi => hi.elim)]
  simp

private theorem dasc_rotate {n : ℕ} (m : Fin (n + 1)) :
    permDoubleAscents (rotate m) = (m.val - 1) + (n - m.val - 1) := by
  have h := permDoubleAscents_add_permDoubleDescents_add_permPeaks_add_permValleys (rotate m)
  rw [peaks_rotate, valleys_rotate, ddes_rotate] at h
  have := m.isLt
  split_ifs at h <;> omega

private theorem rotate_last_lt {n : ℕ} (m : Fin (n + 1)) :
    rotate m ⟨n, by omega⟩ < rotate m ⟨n + 1, by omega⟩ ↔ m.val < n := by
  rw [Fin.lt_def, rotate_val', rotate_val']
  dsimp only
  have := m.isLt
  split_ifs <;> omega


private theorem local_zero_of_le_two {N : ℕ} (hN : N ≤ 2) (τ : Perm N) :
    permDoubleAscents τ = 0 ∧ permDoubleDescents τ = 0 ∧ permPeaks τ = 0 ∧
      permValleys τ = 0 := by
  have := permDoubleAscents_add_permDoubleDescents_add_permPeaks_add_permValleys τ
  omega

private theorem W_appendMax_appendMax {n : ℕ} (τ : Perm (n + 1)) :
    W (appendMax (appendMax τ)) =
      MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 5 * MvPolynomial.X 6 *
        W (appendMax τ) := by
  have hlt : appendMax τ ⟨n, by omega⟩ < appendMax τ ⟨n + 1, by omega⟩ := by
    rw [Fin.lt_def, appendMax_val, appendMax_val]
    have := (τ ⟨n, by omega⟩).isLt
    simp [this]
  unfold W
  rw [ascents_appendMax (appendMax τ), descents_appendMax (appendMax τ),
    lrmax_appendMax (appendMax τ), rlmax_appendMax (appendMax τ), rlmax_appendMax τ,
    lrmin_appendMax (appendMax τ), rlmin_appendMax (appendMax τ),
    dasc_appendMax (appendMax τ), ddes_appendMax (appendMax τ), peaks_appendMax (appendMax τ),
    valleys_appendMax (appendMax τ)]
  simp only [hlt, hlt.asymm, ite_true, ite_false]
  ring

/-- The weight of the first block of a rotation with `a + 1` entries. -/
private noncomputable def αs (a : ℕ) : R10 :=
  (MvPolynomial.X 0 * MvPolynomial.X 2) ^ a * MvPolynomial.X 6 ^ (a - 1) *
    if a = 0 then 1 else MvPolynomial.X 8

/-- The weight of the second block of a rotation with `b + 1` entries. -/
private noncomputable def βs (b : ℕ) : R10 :=
  (MvPolynomial.X 0 * MvPolynomial.X 5) ^ b * MvPolynomial.X 6 ^ (b - 1) *
    if b = 0 then 1 else MvPolynomial.X 9

private theorem W_rotate {n : ℕ} (m : Fin (n + 1)) :
    W (rotate m) = MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 5 *
      MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 ^ 2 * (αs m.val * βs (n - m.val)) := by
  unfold W
  rw [ascents_rotate m, descents_rotate m, lrmax_rotate, rlmax_rotate, lrmin_rotate,
    rlmin_rotate, dasc_rotate, ddes_rotate, peaks_rotate, valleys_rotate]
  unfold αs βs
  have hm := m.isLt
  generalize m.val = a at hm ⊢
  clear m
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
  rw [show a + b + 1 - a = b + 1 by omega, show a + b - a = b by omega]
  rcases a with _ | a <;> rcases b with _ | b <;> simp <;> ring

private theorem W_appendMax_rotate {n : ℕ} (m : Fin (n + 1)) :
    W (appendMax (rotate m)) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 *
      MvPolynomial.X 5 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 ^ 2 * MvPolynomial.X 9 *
        (αs m.val * (MvPolynomial.X 0 * MvPolynomial.X 5 * MvPolynomial.X 6) ^ (n - m.val)) := by
  have hlast := rotate_last_lt m
  have hne : rotate m ⟨n, by omega⟩ ≠ rotate m ⟨n + 1, by omega⟩ := fun e => by
    have := congrArg Fin.val ((rotate m).injective e); simp at this
  have hrev : rotate m ⟨n + 1, by omega⟩ < rotate m ⟨n, by omega⟩ ↔ ¬ m.val < n := by
    rw [← hlast]
    exact ⟨fun h => h.asymm, fun h => lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩
  unfold W
  rw [ascents_appendMax (rotate m), descents_appendMax (rotate m),
    lrmax_appendMax (rotate m), rlmax_appendMax (rotate m), lrmin_appendMax (rotate m),
    rlmin_appendMax (rotate m), dasc_appendMax (rotate m), ddes_appendMax (rotate m),
    peaks_appendMax (rotate m), valleys_appendMax (rotate m)]
  rw [ascents_rotate m, descents_rotate m, lrmax_rotate, lrmin_rotate,
    rlmin_rotate, dasc_rotate, ddes_rotate, peaks_rotate, valleys_rotate]
  simp only [hlast, hrev]
  unfold αs
  have hm := m.isLt
  generalize m.val = a at hm ⊢
  clear hlast hrev hne m
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
  rw [show a + b + 1 - a = b + 1 by omega, show a + b - a = b by omega]
  rcases a with _ | a <;> rcases b with _ | b <;> simp <;> ring

/-! ### The four sequences -/

private noncomputable def cseq (N : ℕ) : R10 :=
  ∑ σ : {σ : Perm N // Good σ}, W σ.val

private noncomputable def eseq (N : ℕ) : R10 :=
  ∑ σ : {σ : Perm N // Good σ}, W (appendMax σ.val)

private noncomputable def rseq : ℕ → R10
  | 0 => 0
  | 1 => 0
  | n + 2 => ∑ m : Fin (n + 1), W (rotate m)

private noncomputable def rseq' : ℕ → R10
  | 0 => 0
  | 1 => 0
  | n + 2 => ∑ m : Fin (n + 1), W (appendMax (rotate m))

private theorem cseq_succ_succ (n : ℕ) : cseq (n + 2) = eseq (n + 1) + rseq (n + 2) := by
  unfold cseq
  rw [← (avoiderEquiv n).sum_comp, Fintype.sum_sum_type]
  rfl

private theorem eseq_succ_succ (n : ℕ) :
    eseq (n + 2) = MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 5 * MvPolynomial.X 6 *
      eseq (n + 1) + rseq' (n + 2) := by
  unfold eseq
  rw [← (avoiderEquiv n).sum_comp, Fintype.sum_sum_type]
  change (∑ σ : {σ : Perm (n + 1) // Good σ}, W (appendMax (appendMax σ.val))) +
      (∑ m : Fin (n + 1), W (appendMax (rotate m))) = _
  simp only [W_appendMax_appendMax, Finset.mul_sum]
  rfl

private theorem sum_good_small {N : ℕ} (hN : N ≤ 1) (f : Perm N → R10) :
    (∑ σ : {σ : Perm N // Good σ}, f σ.val) = f 1 := by
  have hgood (σ : Perm N) : Good σ := by
    intro i j k hij hjk
    have := k.isLt
    change i.val < j.val at hij
    change j.val < k.val at hjk
    omega
  have : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr hN
  rw [Fintype.sum_eq_single ⟨1, hgood 1⟩ fun σ hσ =>
    absurd (Subtype.ext (Subsingleton.elim _ _)) hσ]

private theorem W_one_one : W (1 : Perm 1) =
    MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 := by
  have h1 : permAscents (1 : Perm 1) = 0 := by decide
  have h2 : permDescents (1 : Perm 1) = 0 := by decide
  have h3 : permLeftToRightMaxCount (1 : Perm 1) = 1 := by decide
  have h4 : permRightToLeftMaxCount (1 : Perm 1) = 1 := by decide
  have h5 : permLeftToRightMinCount (1 : Perm 1) = 1 := by decide
  have h6 : permRightToLeftMinCount (1 : Perm 1) = 1 := by decide
  obtain ⟨h7, h8, h9, h10⟩ := local_zero_of_le_two (by omega) (1 : Perm 1)
  simp [W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem cseq_zero : cseq 0 = 1 := by
  unfold cseq
  rw [sum_good_small (by omega)]
  obtain ⟨h7, h8, h9, h10⟩ := local_zero_of_le_two (by omega) (1 : Perm 0)
  simp [W, h7, h8, h9, h10, permAscents, permDescents, permLeftToRightMaxCount,
    permRightToLeftMaxCount, permLeftToRightMinCount, permRightToLeftMinCount]

private theorem cseq_one : cseq 1 =
    MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 := by
  unfold cseq
  rw [sum_good_small (by omega), W_one_one]

private theorem eseq_zero : eseq 0 =
    MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 := by
  unfold eseq
  rw [sum_good_small (by omega) (fun τ => W (appendMax τ)), ← W_one_one]
  congr 1
  exact Equiv.ext fun i => Fin.ext (by
    have h1 := (appendMax (1 : Perm 0) i).isLt
    have h2 := ((1 : Perm 1) i).isLt
    omega)

private theorem eseq_one : eseq 1 = MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 *
    MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 ^ 2 := by
  unfold eseq
  rw [sum_good_small (by omega) (fun τ => W (appendMax τ))]
  have h1 : permAscents (1 : Perm 1) = 0 := by decide
  have h2 : permDescents (1 : Perm 1) = 0 := by decide
  have h3 : permLeftToRightMaxCount (1 : Perm 1) = 1 := by decide
  have h5 : permLeftToRightMinCount (1 : Perm 1) = 1 := by decide
  have h6 : permRightToLeftMinCount (1 : Perm 1) = 1 := by decide
  obtain ⟨h7, h8, h9, h10⟩ := local_zero_of_le_two (by omega) (appendMax (1 : Perm 1))
  simp only [W, ascents_appendMax, descents_appendMax, lrmax_appendMax, rlmax_appendMax,
    lrmin_appendMax, rlmin_appendMax, h1, h2, h3, h5, h6, h7, h8, h9, h10]
  ring


/-! ### Generating functions -/

open PowerSeries

private noncomputable def Eser : PowerSeries R10 := mk eseq
private noncomputable def Aser : PowerSeries R10 := mk αs
private noncomputable def Bser : PowerSeries R10 := mk βs
private noncomputable def Gser : PowerSeries R10 :=
  mk fun b => (MvPolynomial.X 0 * MvPolynomial.X 5 * MvPolynomial.X 6) ^ b

private theorem one_sub_X_mul_C_mul_eq {c : R10} {f g : PowerSeries R10}
    (h0 : coeff 0 f = coeff 0 g)
    (hsucc : ∀ n, coeff (n + 1) f = c * coeff n f + coeff (n + 1) g) :
    (1 - X * C c) * f = g := by
  have h : f = g + X * (C c * f) := by
    ext n
    cases n <;> simp [h0, hsucc, coeff_succ_X_mul, coeff_C_mul, add_comm]
  linear_combination h

private theorem A_rec :
    (1 - X * C (MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 6)) * Aser =
      1 - X * C (MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 6) +
        X * C (MvPolynomial.X 8 * MvPolynomial.X 0 * MvPolynomial.X 2) := by
  refine one_sub_X_mul_C_mul_eq (by simp [Aser, αs]) fun n => ?_
  rcases n with _ | n <;> simp [Aser, αs, coeff_one, coeff_succ_X_mul, coeff_C] <;> ring

private theorem B_rec :
    (1 - X * C (MvPolynomial.X 0 * MvPolynomial.X 5 * MvPolynomial.X 6)) * Bser =
      1 - X * C (MvPolynomial.X 0 * MvPolynomial.X 5 * MvPolynomial.X 6) +
        X * C (MvPolynomial.X 9 * MvPolynomial.X 0 * MvPolynomial.X 5) := by
  refine one_sub_X_mul_C_mul_eq (by simp [Bser, βs]) fun n => ?_
  rcases n with _ | n <;> simp [Bser, βs, coeff_one, coeff_succ_X_mul, coeff_C] <;> ring

private theorem G_rec :
    (1 - X * C (MvPolynomial.X 0 * MvPolynomial.X 5 * MvPolynomial.X 6)) * Gser = 1 := by
  refine one_sub_X_mul_C_mul_eq (by simp [Gser]) fun n => ?_
  simp [Gser, coeff_one, pow_succ, mul_comm]

private theorem rseq_eq (k : ℕ) : rseq (k + 2) = MvPolynomial.X 1 * MvPolynomial.X 2 *
    MvPolynomial.X 5 * MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 ^ 2 * coeff k (Aser * Bser) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  simp only [rseq, W_rotate, Aser, Bser, coeff_mk]
  exact Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.X 1 * MvPolynomial.X 2 *
    MvPolynomial.X 5 * MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 ^ 2 * (αs i * βs (k - i))) (k + 1)

private theorem rseq'_eq (k : ℕ) : rseq' (k + 2) = MvPolynomial.X 0 * MvPolynomial.X 1 *
    MvPolynomial.X 2 ^ 2 * MvPolynomial.X 5 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 ^ 2 *
      MvPolynomial.X 9 * coeff k (Aser * Gser) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  simp only [rseq', W_appendMax_rotate, Aser, Gser, coeff_mk]
  exact Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.X 0 * MvPolynomial.X 1 *
    MvPolynomial.X 2 ^ 2 * MvPolynomial.X 5 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 ^ 2 *
      MvPolynomial.X 9 * (αs i * (MvPolynomial.X 0 * MvPolynomial.X 5 * MvPolynomial.X 6) ^
        (k - i))) (k + 1)

private theorem E_rec :
    (1 - X * C (MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 5 * MvPolynomial.X 6)) *
        Eser =
      C (MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5) +
        X * C (MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 *
          MvPolynomial.X 5 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 5 *
            MvPolynomial.X 6 * (MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 *
              MvPolynomial.X 5)) +
        X * (X * (C (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 *
          MvPolynomial.X 5 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 4 ^ 2 * MvPolynomial.X 9) *
            (Aser * Gser))) := by
  refine one_sub_X_mul_C_mul_eq (by simp [Eser, eseq_zero]) fun n => ?_
  rcases n with _ | n
  · simp [Eser, eseq_zero, eseq_one, coeff_succ_X_mul]
  · simp only [Eser, coeff_mk, eseq_succ_succ, rseq'_eq, map_add, coeff_C, coeff_succ_X_mul,
      coeff_C_mul]
    simp

private theorem coeff_F (N : ℕ) :
    coeff N (classicalStatGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0])) = cseq N := by
  classical
  have h : cseq N = ∑ σ ∈ (Finset.univ.filter fun σ : Perm N => Good σ), W σ :=
    (Finset.sum_subtype _ (fun σ => by simp) W).symm
  rw [h]
  simp only [classicalStatGF, coeff_mk, W, good_iff]

private theorem F_eq : classicalStatGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) =
    1 + X * Eser + X * (X * (C (MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 5 *
      MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 ^ 2) * (Aser * Bser))) := by
  refine PowerSeries.ext fun N => ?_
  rw [coeff_F]
  rcases N with _ | N
  · simp [cseq_zero]
  rcases N with _ | N
  · simp [cseq_one, Eser, eseq_zero, coeff_succ_X_mul]
  · rw [cseq_succ_succ, rseq_eq]
    simp only [map_add, coeff_succ_X_mul, coeff_C_mul, Eser, coeff_mk, coeff_one]
    simp

end ascDesGF_132_321

public section

open ascDesGF_132_321

-- Keep the default bijectivity proofs for the patterns inline in the statement.
set_option backward.proofsInPublic true in
/-- **Ascents and descents over permutations avoiding $132$ and $321$.** Let
$$G = \sum_{n \ge 0} \sum_{\sigma} x^n p^{\mathrm{asc}(\sigma)} q^{\mathrm{des}(\sigma)},$$
where $\sigma$ runs over the permutations of $\{0, 1, \dots, n-1\}$ that avoid both patterns
$132$ and $321$, and $\mathrm{asc}(\sigma)$ and $\mathrm{des}(\sigma)$ are the numbers of ascents
and descents of $\sigma$; $G$ is a formal power series in $x$ with coefficients in
$\mathbb{Q}[p, q]$. Then
$$(1 - px)^3\, G = 1 + x - 3px - 2px^2 + 3p^2x^2 + qx^2 + p^2x^3 - p^3x^3.$$

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Corollary 2
(`integers-2026-A18-cor-2`). -/
public theorem ascDesGF_132_321 :
    let p : PowerSeries (MvPolynomial (Fin 2) ℚ) := PowerSeries.C (MvPolynomial.X 0)
    let q : PowerSeries (MvPolynomial (Fin 2) ℚ) := PowerSeries.C (MvPolynomial.X 1)
    (1 - p * PowerSeries.X) ^ 3 * ascDesGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) =
      1 + PowerSeries.X - 3 * p * PowerSeries.X - 2 * p * PowerSeries.X ^ 2 +
        3 * p ^ 2 * PowerSeries.X ^ 2 + q * PowerSeries.X ^ 2 + p ^ 2 * PowerSeries.X ^ 3 -
        p ^ 3 * PowerSeries.X ^ 3 := by
  dsimp only
  rw [show ascDesGF _ _ = _ from series_eq]
  let x : PowerSeries R := PowerSeries.X
  let d : PowerSeries R := 1 - x * PowerSeries.C P
  calc
    _ = d ^ 3 + x * d ^ 2 * (d * positiveLengths) := by dsimp [d, x]; ring
    _ = d ^ 3 + x * d ^ 2 + x ^ 2 * PowerSeries.C Q * (d * (d * weightedGeometric)) := by
      rw [show d * positiveLengths = _ from positiveLengths_rec]
      ring
    _ = d ^ 3 + x * d ^ 2 + x ^ 2 * PowerSeries.C Q := by
      rw [show d * weightedGeometric = _ from weightedGeometric_rec,
        show d * geometric = _ from geometric_rec, mul_one]
    _ = _ := by dsimp [d, x]; ring


set_option backward.proofsInPublic true in
set_option linter.unusedVariables false in -- the statement binds `z`, which it does not use
set_option maxHeartbeats 400000 in -- elaborating the 41-term polynomial of the statement
/-- **Ten classical statistics over permutations avoiding $132$ and $321$.** Let $F$ be the
joint generating function of the ten classical statistics over the permutations avoiding both
patterns $132$ and $321$: a formal power series in $x$ over
$\mathbb{Q}[p, q, u, v, s, t, y, z, \ell, m]$ in which $x$ marks the length and
$p, q, u, v, s, t, y, z, \ell, m$ mark the numbers of ascents, descents, left-to-right maxima,
right-to-left maxima, left-to-right minima, right-to-left minima, double ascents, double
descents, peaks and valleys, respectively. Then $(1 - ptxy)(1 - puxy)(1 - ptuxy)\, F$ equals
$$
1 + stuvx + pst^2u^2vx^2 + qs^2tuv^2x^2 + mpqs^2t^2u^2vx^3 + mpqs^2t^2uv^2x^3 +
\ell pqs^2tu^2v^2x^3 + \ell mp^2qs^2t^2u^3vx^4 + \ell mp^2qs^2t^2u^2v^2x^4 - ptxy - puxy -
pqs^2tu^2v^2x^3y - pst^2uvx^2y - pstu^2vx^2y - pst^2u^2vx^2y - p^2st^3u^2vx^3y -
p^2st^2u^3vx^3y - pqs^2t^2uv^2x^3y - ptuxy - pqs^2t^2u^2v^2x^3y - mp^2qs^2t^2u^3vx^4y -
\ell p^2qs^2t^2u^2v^2x^4y - mp^2qs^2t^2u^2v^2x^4y - mp^2qs^2t^3u^2v^2x^4y -
\ell p^2qs^2t^2u^3v^2x^4y - \ell mp^3qs^2t^3u^3v^2x^5y + p^2tux^2y^2 + p^2t^2ux^2y^2 +
p^2tu^2x^2y^2 + p^2st^2u^2vx^3y^2 + p^2st^3u^2vx^3y^2 + p^2st^2u^3vx^3y^2 +
p^3st^3u^3vx^4y^2 + p^2qs^2t^2u^2v^2x^4y^2 + p^2qs^2t^3u^2v^2x^4y^2 +
p^2qs^2t^2u^3v^2x^4y^2 + \ell p^3qs^2t^3u^3v^2x^5y^2 + mp^3qs^2t^3u^3v^2x^5y^2 -
p^3t^2u^2x^3y^3 - p^3st^3u^3vx^4y^3 - p^3qs^2t^3u^3v^2x^5y^3.
$$

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 3
(`integers-2026-A18-thm-3`). -/
public theorem classicalStatGF_132_321 :
    let x : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.X
    let p : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 0)
    let q : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 1)
    let u : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 2)
    let v : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 3)
    let s : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 4)
    let t : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 5)
    let y : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 6)
    let z : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 7)
    let ℓ : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 8)
    let m : PowerSeries (MvPolynomial (Fin 10) ℚ) := PowerSeries.C (MvPolynomial.X 9)
    ((1 - p * t * x * y) * (1 - p * u * x * y) * (1 - p * t * u * x * y)) *
        classicalStatGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) =
      1 + s * t * u * v * x + p * s * t ^ 2 * u ^ 2 * v * x ^ 2 + q * s ^ 2 * t * u * v ^ 2 * x ^ 2
        + m * p * q * s ^ 2 * t ^ 2 * u ^ 2 * v * x ^ 3 + m * p * q * s ^ 2 * t ^ 2 * u * v ^ 2 *
        x ^ 3 + ℓ * p * q * s ^ 2 * t * u ^ 2 * v ^ 2 * x ^ 3 + ℓ * m * p ^ 2 * q * s ^ 2 * t ^ 2 *
        u ^ 3 * v * x ^ 4 + ℓ * m * p ^ 2 * q * s ^ 2 * t ^ 2 * u ^ 2 * v ^ 2 * x ^ 4 - p * t * x *
        y - p * u * x * y - p * q * s ^ 2 * t * u ^ 2 * v ^ 2 * x ^ 3 * y - p * s * t ^ 2 * u * v *
        x ^ 2 * y - p * s * t * u ^ 2 * v * x ^ 2 * y - p * s * t ^ 2 * u ^ 2 * v * x ^ 2 * y
        - p ^ 2 * s * t ^ 3 * u ^ 2 * v * x ^ 3 * y - p ^ 2 * s * t ^ 2 * u ^ 3 * v * x ^ 3 * y - p
        * q * s ^ 2 * t ^ 2 * u * v ^ 2 * x ^ 3 * y - p * t * u * x * y - p * q * s ^ 2 * t ^ 2 *
        u ^ 2 * v ^ 2 * x ^ 3 * y - m * p ^ 2 * q * s ^ 2 * t ^ 2 * u ^ 3 * v * x ^ 4 * y - ℓ *
        p ^ 2 * q * s ^ 2 * t ^ 2 * u ^ 2 * v ^ 2 * x ^ 4 * y - m * p ^ 2 * q * s ^ 2 * t ^ 2 *
        u ^ 2 * v ^ 2 * x ^ 4 * y - m * p ^ 2 * q * s ^ 2 * t ^ 3 * u ^ 2 * v ^ 2 * x ^ 4 * y - ℓ *
        p ^ 2 * q * s ^ 2 * t ^ 2 * u ^ 3 * v ^ 2 * x ^ 4 * y - ℓ * m * p ^ 3 * q * s ^ 2 * t ^ 3 *
        u ^ 3 * v ^ 2 * x ^ 5 * y + p ^ 2 * t * u * x ^ 2 * y ^ 2 + p ^ 2 * t ^ 2 * u * x ^ 2 *
        y ^ 2 + p ^ 2 * t * u ^ 2 * x ^ 2 * y ^ 2 + p ^ 2 * s * t ^ 2 * u ^ 2 * v * x ^ 3 * y ^ 2
        + p ^ 2 * s * t ^ 3 * u ^ 2 * v * x ^ 3 * y ^ 2 + p ^ 2 * s * t ^ 2 * u ^ 3 * v * x ^ 3 *
        y ^ 2 + p ^ 3 * s * t ^ 3 * u ^ 3 * v * x ^ 4 * y ^ 2 + p ^ 2 * q * s ^ 2 * t ^ 2 * u ^ 2 *
        v ^ 2 * x ^ 4 * y ^ 2 + p ^ 2 * q * s ^ 2 * t ^ 3 * u ^ 2 * v ^ 2 * x ^ 4 * y ^ 2 + p ^ 2 *
        q * s ^ 2 * t ^ 2 * u ^ 3 * v ^ 2 * x ^ 4 * y ^ 2 + ℓ * p ^ 3 * q * s ^ 2 * t ^ 3 * u ^ 3 *
        v ^ 2 * x ^ 5 * y ^ 2 + m * p ^ 3 * q * s ^ 2 * t ^ 3 * u ^ 3 * v ^ 2 * x ^ 5 * y ^ 2
        - p ^ 3 * t ^ 2 * u ^ 2 * x ^ 3 * y ^ 3 - p ^ 3 * s * t ^ 3 * u ^ 3 * v * x ^ 4 * y ^ 3
        - p ^ 3 * q * s ^ 2 * t ^ 3 * u ^ 3 * v ^ 2 * x ^ 5 * y ^ 3
 := by
  dsimp only
  have hF := F_eq
  have hE := E_rec
  have hA := A_rec
  have hB := B_rec
  have hG := G_rec
  simp only [map_mul, map_sub, map_pow] at hF hE hA hB hG
  linear_combination
    ((1 - PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 5) * PowerSeries.X *
        PowerSeries.C (MvPolynomial.X 6)) *
      (1 - PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 2) * PowerSeries.X *
        PowerSeries.C (MvPolynomial.X 6)) *
      (1 - PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 5) *
        PowerSeries.C (MvPolynomial.X 2) * PowerSeries.X * PowerSeries.C (MvPolynomial.X 6))) * hF +
    (PowerSeries.X * (1 - PowerSeries.X * (PowerSeries.C (MvPolynomial.X 0) *
        PowerSeries.C (MvPolynomial.X 5) * PowerSeries.C (MvPolynomial.X 6))) *
      (1 - PowerSeries.X * (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 2) *
        PowerSeries.C (MvPolynomial.X 6)))) * hE +
    (PowerSeries.X ^ 3 * (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
        PowerSeries.C (MvPolynomial.X 2) ^ 2 * PowerSeries.C (MvPolynomial.X 5) ^ 2 *
        PowerSeries.C (MvPolynomial.X 3) * PowerSeries.C (MvPolynomial.X 4) ^ 2 *
        PowerSeries.C (MvPolynomial.X 9)) *
      ((1 - PowerSeries.X * (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 5) *
        PowerSeries.C (MvPolynomial.X 6))) * Gser) +
     PowerSeries.X ^ 2 * (PowerSeries.C (MvPolynomial.X 1) * PowerSeries.C (MvPolynomial.X 2) *
        PowerSeries.C (MvPolynomial.X 5) * PowerSeries.C (MvPolynomial.X 3) ^ 2 *
        PowerSeries.C (MvPolynomial.X 4) ^ 2) *
      (1 - PowerSeries.X * (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 2) *
        PowerSeries.C (MvPolynomial.X 5) * PowerSeries.C (MvPolynomial.X 6))) *
      ((1 - PowerSeries.X * (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 5) *
        PowerSeries.C (MvPolynomial.X 6))) * Bser)) * hA +
    (PowerSeries.X ^ 3 * (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 1) *
        PowerSeries.C (MvPolynomial.X 2) ^ 2 * PowerSeries.C (MvPolynomial.X 5) ^ 2 *
        PowerSeries.C (MvPolynomial.X 3) * PowerSeries.C (MvPolynomial.X 4) ^ 2 *
        PowerSeries.C (MvPolynomial.X 9)) *
      (1 - PowerSeries.X * (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 2) *
        PowerSeries.C (MvPolynomial.X 6)) + PowerSeries.X * (PowerSeries.C (MvPolynomial.X 8) *
        PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 2)))) * hG +
    (PowerSeries.X ^ 2 * (PowerSeries.C (MvPolynomial.X 1) * PowerSeries.C (MvPolynomial.X 2) *
        PowerSeries.C (MvPolynomial.X 5) * PowerSeries.C (MvPolynomial.X 3) ^ 2 *
        PowerSeries.C (MvPolynomial.X 4) ^ 2) *
      (1 - PowerSeries.X * (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 2) *
        PowerSeries.C (MvPolynomial.X 5) * PowerSeries.C (MvPolynomial.X 6))) *
      (1 - PowerSeries.X * (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 2) *
        PowerSeries.C (MvPolynomial.X 6)) + PowerSeries.X * (PowerSeries.C (MvPolynomial.X 8) *
        PowerSeries.C (MvPolynomial.X 0) * PowerSeries.C (MvPolynomial.X 2)))) * hB

end

end MetaMathlibExt
