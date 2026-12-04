/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Complement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import all MathlibExt.Combinatorics.Tiling.PeriodicZ2.Lattice
import all MathlibExt.Combinatorics.Tiling.PeriodicZ2.WeakPeriodicity

/-!
# Periodic tilings of the integer plane

Bhattacharya's periodic tiling theorem for a single finite translational tile of `ℤ × ℤ`.

The proof is adapted from the repository's formalization in
`FormalizedPapers/Combinatorics/Bhattacharya2016/PeriodicTilings/Existence.lean`. See
[Siddhartha Bhattacharya, *Periodicity and decidability of tilings of Z²*](https://arxiv.org/abs/1602.05738v1),
Theorem 1.1.
-/

open scoped Pointwise BigOperators

local notation "G" => ℤ × ℤ

namespace MathlibExt.PeriodicZ2

private lemma periodic_finiteIndex {A : Type*} (f : G → A) {a b : G}
    (ha : Function.Periodic f a) (hb : Function.Periodic f b)
    (hd : det a b ≠ 0) : (periods f).FiniteIndex :=
  finiteIndex_of_det ha hb hd

private lemma separated_nat {ι : Type*} (S : Finset ι)
    (p : ι → G) (f : ι → G → ℕ) (c : G → ℕ)
    (hp : ∀ i ∈ S, p i ≠ 0) (hf : ∀ i ∈ S, Function.Periodic (f i) (p i))
    (hc : ∀ x, ∑ i ∈ S, f i x = c x) :
    ∃ (T : Finset ι) (q : ι → G) (u : ι → G → ℕ),
      (∀ i ∈ T, q i ≠ 0) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → det (q i) (q j) ≠ 0) ∧
      (∀ i ∈ T, Function.Periodic (u i) (q i)) ∧ (∀ x, ∑ i ∈ T, u i x = c x) := by
  classical
  induction S using Finset.strongInductionOn generalizing p f with
  | _ S ih =>
    by_cases hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det (p i) (p j) ≠ 0
    · exact ⟨S, p, f, hp, hd, hf, hc⟩
    push Not at hd
    obtain ⟨i, hi, j, hj, hij, hd⟩ := hd
    obtain ⟨a, b, ha, hb, hab⟩ := common_period_of_det_zero (p i) (p j) (hp i hi) (hp j hj) hd
    let q := Function.update p i (a • p i)
    let u := Function.update f i (f i + f j)
    apply ih (S.erase j) (Finset.erase_ssubset hj) q u
    · intro k hk
      by_cases hki : k = i
      · subst k
        simp only [q, Function.update_self]
        exact smul_ne_zero ha (hp i hi)
      · simpa [q, hki] using hp k (Finset.mem_of_mem_erase hk)
    · intro k hk
      by_cases hki : k = i
      · subst k
        simp only [q, u, Function.update_self]
        apply (hf i hi).zsmul a |>.add
        rw [hab]
        exact (hf j hj).zsmul b
      · simpa [q, u, hki] using hf k (Finset.mem_of_mem_erase hk)
    · intro x
      have his : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      rw [← Finset.add_sum_erase _ _ his]
      have he : ∑ k ∈ (S.erase j).erase i, u k x =
          ∑ k ∈ (S.erase j).erase i, f k x := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [u, (Finset.mem_erase.mp hk).1]
      rw [he]
      simp only [u, Function.update_self, Pi.add_apply]
      have h1 := hc x
      rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ his] at h1
      simpa [add_assoc, add_comm, add_left_comm] using h1

private lemma disjoint_decomposition {ι : Type*} [Fintype ι]
    (v : ι → G) (hv : Function.Injective v) (o : ι) (ho : v o = 0)
    (c : G → Bool) (hc : AddSubgroup.IsComplement (Set.range v) {x | c x = true}) :
    ∃ (L : AddSubgroup G) (_hL : L.FiniteIndex)
      (T : Finset (G ⧸ L)) (p : T → G) (u : T → G → ℕ),
      (∀ i, p i ≠ 0) ∧ (Pairwise fun i j => det (p i) (p j) ≠ 0) ∧
      (∀ i, Function.Periodic (u i) (p i)) ∧
      ∀ x, ∑ i, ∑ j, u i (x - v j) = 1 := by
  classical
  obtain ⟨d, hd, L, hL, hcos⟩ := weak_periodic_tiling v hv o ho c hc
  let : L.FiniteIndex := hL
  let : Fintype (G ⧸ L) := Fintype.ofFinite _
  choose p hp hpL hper using hcos
  let u : (G ⧸ L) → G → ℕ := fun q x =>
    if (QuotientAddGroup.mk x : G ⧸ L) = q then Bool.toNat (d x) else 0
  have hu (q : G ⧸ L) : Function.Periodic (u q) (p q) := by
    intro x
    have hq : (QuotientAddGroup.mk (x + p q) : G ⧸ L) = QuotientAddGroup.mk x :=
      QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa only [add_sub_cancel_left] using hpL q)
    simp only [u, hq]
    split_ifs with he
    · rw [hper q x he]
    · rfl
  have hsum (x : G) : ∑ q, u q x = Bool.toNat (d x) := by simp [u]
  obtain ⟨T, p', u', hp', hsep, hu', hsum'⟩ := separated_nat Finset.univ p u
    (fun x => Bool.toNat (d x)) (fun q _ => hp q) (fun q _ => hu q) hsum
  refine ⟨L, hL, T, fun i => p' i, fun i => u' i, fun i => hp' i i.2, ?_, ?_, ?_⟩
  · intro i j hij
    exact hsep i i.2 j j.2 (fun he => hij (Subtype.ext he))
  · intro i
    exact hu' i i.2
  · intro x
    rw [Finset.sum_comm]
    have he (j : ι) : ∑ i : T, u' i (x - v j) = Bool.toNat (d (x - v j)) := by
      rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach T (fun i => u' i (x - v j))]
      exact hsum' _
    simp_rw [he]
    exact (isComplement_range_iff_sum_toNat_eq_one v hv d).mp hd x

private lemma nonparallel_partition_periodic {κ : Type*} [Fintype κ]
    (E : κ → G → ℕ) (p : κ → G)
    (hp : ∀ i, Function.Periodic (E i) (p i))
    (hsep : Pairwise fun i j => det (p i) (p j) ≠ 0)
    (hs : ∀ x, ∑ i, E i x = 1) :
    ∃ L : AddSubgroup G, L.FiniteIndex ∧ ∀ i, ∀ g ∈ L, Function.Periodic (E i) g := by
  classical
  let H : κ → κ → AddSubgroup G := fun i j => if i = j then ⊤ else
    AddSubgroup.zmultiples (p i) ⊔ AddSubgroup.zmultiples (p j)
  have hH (i j : κ) : (H i j).FiniteIndex := by
    by_cases hij : i = j
    · simp only [H, ite_eq_left hij]; infer_instance
    · simp only [H, ite_eq_right hij]
      exact finiteIndex_of_det
        (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples (p i)))
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples (p j))) (hsep hij)
  let L : AddSubgroup G := ⨅ i, ⨅ j, H i j
  have hL : L.FiniteIndex := AddSubgroup.finiteIndex_iInf
    (fun i => AddSubgroup.finiteIndex_iInf (hH i))
  have hLH (i j : κ) (hij : i ≠ j) : L ≤
      AddSubgroup.zmultiples (p i) ⊔ AddSubgroup.zmultiples (p j) := by
    have hh : L ≤ H i j := iInf_le_of_le i (iInf_le _ j)
    simpa only [H, ite_eq_right hij] using hh
  have hle (i : κ) (x : G) : E i x ≤ 1 := by
    rw [← hs x]
    exact Finset.single_le_sum (f := fun j => E j x) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hdisj (i j : κ) (hij : i ≠ j) (x : G) (hi : E i x = 1) : E j x = 0 := by
    have h1 := hs x
    have h2 := Finset.single_le_sum (f := fun k => E k x)
      (fun k _ => Nat.zero_le _) (show j ∈ Finset.univ.erase i by simp [hij.symm])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi] at h1
    omega
  have hone (i : κ) (g : G) (hg : g ∈ L) (x : G) (hx : E i x = 1) : E i (x + g) = 1 := by
    have hother (j : κ) (hji : j ≠ i) : E j (x + g) = 0 := by
      obtain ⟨r, s, he⟩ := two_span_decompose (hLH i j hji.symm hg)
      rw [he, ← add_assoc, (hp j).zsmul s]
      apply hdisj i j hji.symm
      rw [(hp i).zsmul r]
      exact hx
    have hh := hs (x + g)
    rw [Finset.sum_eq_single i] at hh
    · exact hh
    · intro j hj hji; exact hother j hji
    · simp
  refine ⟨L, hL, ?_⟩
  intro i g hg x
  by_cases hx : E i x = 1
  · rw [hx, hone i g hg x hx]
  · have hx0 : E i x = 0 := by have := hle i x; omega
    by_cases hy : E i (x + g) = 1
    · have hh := hone i (-g) (L.neg_mem hg) (x + g) hy
      simp only [add_neg_cancel_right] at hh
      exact False.elim (hx hh)
    · have hy0 : E i (x + g) = 0 := by have := hle i (x + g); omega
      rw [hx0, hy0]

private lemma periodic_word_exists {A : Type*} [Finite A] (f : ℤ → A) (r : ℕ) :
    ∃ d : ℤ → A, ∃ l s : ℤ, 0 < l ∧ Function.Periodic d l ∧
      (∀ x, d x = f (s + x % l)) ∧ f s = f (s + l) ∧
      ∀ x : ℤ, ∃ y : ℤ, ∀ t : ℤ, -(r : ℤ) ≤ t → t ≤ r → d (x + t) = f (y + t) := by
  classical
  let m : ℕ := 2 * r + 1
  let pat : ℕ → Fin m → A := fun n j => f ((n : ℤ) * m + (j : ℕ) - r)
  obtain ⟨a, b, hab, hpat⟩ := Finite.exists_ne_map_eq_of_infinite pat
  have hswap : ∃ a b : ℕ, a < b ∧ pat a = pat b := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hpat⟩
    · exact ⟨b, a, h, hpat.symm⟩
  obtain ⟨a, b, hab, hpat⟩ := hswap
  let s : ℤ := (a : ℤ) * m
  let l : ℤ := (b : ℤ) * m - s
  have hm : (0 : ℤ) < m := by dsimp [m]; omega
  have hl : (m : ℤ) ≤ l := by
    have hab' : (a : ℤ) + 1 ≤ b := by exact_mod_cast hab
    dsimp [l, s]
    nlinarith
  have hl0 : 0 < l := lt_of_lt_of_le hm hl
  have hedge (t : ℤ) (ht0 : -(r : ℤ) ≤ t) (ht1 : t ≤ r) : f (s + t) = f (s + l + t) := by
    have hn0 : 0 ≤ t + r := by omega
    have hn1 : (t + r).toNat < m := by
      rw [Int.toNat_lt hn0]
      dsimp [m]
      omega
    have hh := congrFun hpat ⟨(t + r).toNat, hn1⟩
    dsimp [pat] at hh
    rw [Int.toNat_of_nonneg hn0] at hh
    convert hh using 1 <;> dsimp [s, l] <;> congr 1 <;> ring
  let d : ℤ → A := fun n => f (s + n % l)
  refine ⟨d, l, s, hl0, ?_, fun _ => rfl, ?_, ?_⟩
  · intro x
    simp [d]
  · simpa only [add_zero] using hedge 0 (by omega) (by omega)
  · intro x
    let q : ℤ := x % l
    have hq0 : 0 ≤ q := Int.emod_nonneg _ hl0.ne'
    have hql : q < l := Int.emod_lt_of_pos _ hl0
    refine ⟨s + q, ?_⟩
    intro t ht0 ht1
    change f (s + (x + t) % l) = f (s + q + t)
    have hmod : (x + t) % l = (q + t) % l := by
      simp only [q, Int.add_emod, Int.emod_emod]
    rw [hmod]
    have hr : 2 * (r : ℤ) < l := by dsimp [m] at hl; omega
    by_cases hneg : q + t < 0
    · have h0 : 0 ≤ q + t + l := by omega
      have h1 : q + t + l < l := by omega
      have hrem : (q + t) % l = q + t + l := by
        rw [← Int.add_emod_right (q + t) l]
        exact Int.emod_eq_of_lt h0 h1
      rw [hrem]
      have hh := hedge (q + t) (by omega) (by omega)
      simpa [add_assoc, add_comm, add_left_comm] using hh.symm
    · by_cases hhigh : l ≤ q + t
      · have h0 : 0 ≤ q + t - l := by omega
        have h1 : q + t - l < l := by omega
        have hrem : (q + t) % l = q + t - l := by
          have hmod' : (q + t - l) % l = (q + t) % l := by simp
          rw [← hmod']
          exact Int.emod_eq_of_lt h0 h1
        rw [hrem]
        have hh := hedge (q + t - l) (by omega) (by omega)
        convert hh using 1
        congr 1
        ring
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]
        congr 1
        ring

private def rectFold (m : ℕ) (w : ℤ → Fin m → Fin 2) (x : G) : ℕ :=
  if hm : 0 < m then w x.2 ⟨(x.1 % (m : ℤ)).toNat,
    by rw [Int.toNat_lt (Int.emod_nonneg _ (by omega))]; exact Int.emod_lt_of_pos _ (by omega)⟩
  else 0

private lemma rectFold_periodic (m : ℕ) (hm : 0 < m) (w : ℤ → Fin m → Fin 2) :
    Function.Periodic (rectFold m w) (m, 0) := by
  intro x
  simp only [rectFold, dite_eq_left hm, Prod.fst_add, Prod.snd_add, add_zero]
  congr 2
  simp

private lemma rectFold_vertical (m : ℕ) (hm : 0 < m) (w : ℤ → Fin m → Fin 2) (l : ℤ)
    (hl : Function.Periodic w l) : Function.Periodic (rectFold m w) (0, l) := by
  intro x
  simp only [rectFold, dite_eq_left hm, Prod.fst_add, Prod.snd_add, add_zero]
  rw [hl x.2]

private lemma horizontal_mod (D : G → ℕ) (m : ℕ) (hp : Function.Periodic D (m, 0)) (x y : ℤ) :
    D (x % (m : ℤ), y) = D (x, y) := by
  have he := hp.zsmul (x / (m : ℤ)) (x % (m : ℤ), y)
  have ha : (x % (m : ℤ), y) + (x / (m : ℤ)) • ((m : ℤ), 0) = (x, y) := by
    ext
    · change x % m + (x / (m : ℤ)) * m = x
      exact Int.emod_add_ediv_mul _ _
    · simp
  rw [ha] at he
  exact he.symm

private lemma vertical_mod (E : G → ℕ) (n : ℕ) (hp : Function.Periodic E (0, n))
    (x y z : ℤ) (h : (y : ZMod n) = (z : ZMod n)) : E (x, y) = E (x, z) := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub y z n).mp h
  obtain ⟨k, hk⟩ := hd
  have he := hp.zsmul k (x, y)
  have ha : (x, y) + k • (0, (n : ℤ)) = (x, z) := by
    ext
    · simp
    · change y + k * n = z
      nlinarith
  rw [ha] at he
  exact he.symm

private lemma periodic_strip_retile {ι : Type*} [Fintype ι]
    (v : ι → G) (D E : G → ℕ) (m : ℕ) (hm : 0 < m)
    (hD : Function.Periodic D (m, 0))
    (_hE : Function.Periodic E (m, 0))
    (hEfin : (periods E).FiniteIndex)
    (hD1 : ∀ x, D x ≤ 1) (_hE1 : ∀ x, E x ≤ 1)
    (hcov : ∀ x, ∑ i, D (x - v i) = E x) :
    ∃ D' : G → ℕ, (periods D').FiniteIndex ∧ ∀ x, ∑ i, D' (x - v i) = E x := by
  classical
  let n := (periods E).index
  have hn : n ≠ 0 := hEfin.index_ne_zero
  have hEp : Function.Periodic E (0, (n : ℤ)) := by
    have h := (periods E).nsmul_index_mem (0, 1)
    simpa [n, periods] using h
  let f : ℤ → (Fin m → Fin 2) × ZMod n := fun y =>
    (fun r => ⟨D ((r : ℤ), y), by have := hD1 ((r : ℤ), y); omega⟩, y)
  let r : ℕ := Finset.univ.sup (fun i : ι => (v i).2.natAbs)
  have hr (i : ι) : |(v i).2| ≤ (r : ℤ) := by
    have h := Finset.le_sup (f := fun i : ι => (v i).2.natAbs) (Finset.mem_univ i)
    have hh : ((v i).2.natAbs : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr h
    simpa only [Int.natCast_natAbs] using hh
  let : NeZero n := ⟨hn⟩
  obtain ⟨w, l, s, hl0, hl, hwdef, hsend, hw⟩ := periodic_word_exists f r
  let d : ℤ → Fin m → Fin 2 := fun y => (w y).1
  let e : G → ℕ := rectFold m d
  have hed : Function.Periodic e (m, 0) := rectFold_periodic m hm d
  have hel : Function.Periodic e (0, l) := rectFold_vertical m hm d l
    (fun y => congrArg Prod.fst (hl y))
  have hef : (periods e).FiniteIndex := periodic_finiteIndex e hed hel (by
    simp only [det, mul_zero, sub_zero]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr hm.ne') hl0.ne')
  have hln : (l : ZMod n) = 0 := by
    have h := congrArg Prod.snd hsend
    change (s : ZMod n) = ((s + l : ℤ) : ZMod n) at h
    rw [Int.cast_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hmod (y : ℤ) : (w y).2 = ((s + y : ℤ) : ZMod n) := by
    rw [hwdef]
    change ((s + y % l : ℤ) : ZMod n) = ((s + y : ℤ) : ZMod n)
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) (Int.emod_add_mul_ediv y l)
    simp only [Int.cast_add, Int.cast_mul, hln, zero_mul, add_zero] at hh
    simp only [Int.cast_add, hh]
  have hecov (x : G) : ∑ i, e (x - v i) = E (x.1, x.2 + s) := by
    obtain ⟨a, ha⟩ := hw x.2
    have hphase : (a : ZMod n) = ((x.2 + s : ℤ) : ZMod n) := by
      have hh := congrArg Prod.snd (ha 0 (by omega) (by omega))
      simp only [add_zero, hmod] at hh
      exact hh.symm.trans (by rw [add_comm])
    have hvals (i : ι) : e (x - v i) = D ((x.1, a) - v i) := by
      have hri := abs_le.mp (hr i)
      have hh := congrArg Prod.fst (ha (-(v i).2) (by omega) (by omega))
      dsimp [e, rectFold]
      rw [dite_eq_left hm]
      change (d (x.2 - (v i).2) ⟨((x.1 - (v i).1) % (m : ℤ)).toNat, _⟩ : ℕ) = _
      change (w (x.2 - (v i).2)).1 = (f (a - (v i).2)).1 at hh
      dsimp only [d]
      rw [hh]
      change D ((((x.1 - (v i).1) % (m : ℤ)).toNat : ℤ), a - (v i).2) = _
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      exact horizontal_mod D m hD _ _
    simp_rw [hvals]
    rw [hcov]
    exact vertical_mod E n hEp x.1 a (x.2 + s) hphase
  let D' : G → ℕ := fun x => e (x + (0, -s))
  have hdper (g : G) (hg : Function.Periodic e g) : Function.Periodic D' g := by
    intro x
    dsimp [D']
    rw [add_right_comm, hg]
  refine ⟨D', periodic_finiteIndex D' (hdper _ hed) (hdper _ hel) ?_, ?_⟩
  · simp only [det, mul_zero, sub_zero]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr hm.ne') hl0.ne'
  · intro x
    have hh := hecov (x + (0, -s))
    have heq (i : ι) : D' (x - v i) = e (x + (0, -s) - v i) := by
      dsimp [D']; rw [sub_add_eq_add_sub]
    simp_rw [heq]
    simpa using hh

private def bezoutEquiv (u v a b : ℤ) (h : u * a + v * b = 1) : G ≃+ G where
  toFun x := (a * x.1 + b * x.2, -v * x.1 + u * x.2)
  invFun y := (u * y.1 - b * y.2, v * y.1 + a * y.2)
  left_inv := by
    intro x
    ext <;> dsimp <;> nlinarith [congrArg (fun t => t * x.1) h, congrArg (fun t => t * x.2) h]
  right_inv := by
    intro x
    ext <;> dsimp <;> nlinarith [congrArg (fun t => t * x.1) h, congrArg (fun t => t * x.2) h]
  map_add' := by
    intro x y
    ext <;> dsimp <;> ring

private lemma rectify (p : G) (hp : p ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ e : G ≃+ G, e p = ((m : ℤ), 0) := by
  have hg : 0 < Int.gcd p.1 p.2 := by
    by_cases hx : p.1 = 0
    · have hy : p.2 ≠ 0 := by intro he; exact hp (Prod.ext hx he)
      simpa [hx] using Int.natAbs_pos.mpr hy
    · exact Int.gcd_pos_of_ne_zero_left p.2 hx
  obtain ⟨m, u, v, hm, huv, hu, hv⟩ := Int.exists_gcd_one' hg
  have he : u * Int.gcdA u v + v * Int.gcdB u v = 1 := by
    rw [← Int.gcd_eq_gcd_ab, huv]
    rfl
  refine ⟨m, hm, bezoutEquiv u v (Int.gcdA u v) (Int.gcdB u v) he, ?_⟩
  ext <;> dsimp [bezoutEquiv] <;> rw [hu, hv]
  · nlinarith [congrArg (fun t : ℤ => t * m) he]
  · ring

private lemma periods_comp_equiv {A : Type*} (f : G → A) (e : G ≃+ G)
    (hf : (periods f).FiniteIndex) : (periods (f ∘ e)).FiniteIndex := by
  let : (periods f).FiniteIndex := hf
  have he : periods (f ∘ e) = (periods f).comap e.toAddMonoidHom := by
    ext g
    change (∀ x, f (e (x + g)) = f (e x)) ↔ ∀ y, f (y + e g) = f y
    simp only [map_add]
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := e.surjective y
      exact h x
    · intro h x
      exact h (e x)
  rw [he]
  infer_instance

private lemma periodic_retile_piece {ι : Type*} [Fintype ι]
    (v : ι → G) (D E : G → ℕ) (p : G) (hp : p ≠ 0)
    (hD : Function.Periodic D p) (hEf : (periods E).FiniteIndex)
    (hD1 : ∀ x, D x ≤ 1) (hE1 : ∀ x, E x ≤ 1)
    (hcov : ∀ x, ∑ i, D (x - v i) = E x) :
    ∃ D' : G → ℕ, (periods D').FiniteIndex ∧ ∀ x, ∑ i, D' (x - v i) = E x := by
  classical
  obtain ⟨m, hm, e, hep⟩ := rectify p hp
  let D₁ : G → ℕ := D ∘ e.symm
  let E₁ : G → ℕ := E ∘ e.symm
  have hD₁ : Function.Periodic D₁ (m, 0) := by
    intro x
    dsimp [D₁]
    rw [← hep, map_add, e.symm_apply_apply, hD]
  have hE₁ : Function.Periodic E₁ (m, 0) := by
    intro x
    dsimp [E₁]
    rw [← hep, map_add, e.symm_apply_apply, ← hcov, ← hcov]
    apply Finset.sum_congr rfl
    intro i hi
    rw [add_sub_right_comm, hD]
  have hc₁ (x : G) : ∑ i, D₁ (x - e (v i)) = E₁ x := by
    simpa only [D₁, E₁, Function.comp_def, map_sub, e.symm_apply_apply] using hcov (e.symm x)
  obtain ⟨d, hdf, hdcov⟩ := periodic_strip_retile (fun i => e (v i)) D₁ E₁ m hm hD₁ hE₁
    (periods_comp_equiv E e.symm hEf) (fun x => hD1 (e.symm x)) (fun x => hE1 (e.symm x)) hc₁
  refine ⟨d ∘ e, periods_comp_equiv d e hdf, ?_⟩
  intro x
  simpa only [Function.comp_def, E₁, map_sub, e.symm_apply_apply] using hdcov (e x)

private lemma total_periodic_nat {ι : Type*} [Fintype ι]
    (v : ι → G) (hv : Function.Injective v) (o : ι) (ho : v o = 0)
    (c : G → Bool) (hc : AddSubgroup.IsComplement (Set.range v) {x | c x = true}) :
    ∃ d : G → ℕ, (periods d).FiniteIndex ∧ ∀ x, ∑ i, d (x - v i) = 1 := by
  classical
  let : Nonempty ι := ⟨o⟩
  obtain ⟨L, hL, T, p, u, hp, hsep, hu, hsum⟩ := disjoint_decomposition v hv o ho c hc
  let E : T → G → ℕ := fun i x => ∑ j, u i (x - v j)
  have hEp (i : T) : Function.Periodic (E i) (p i) := by
    intro x
    dsimp [E]
    apply Finset.sum_congr rfl
    intro j hj
    rw [add_sub_right_comm, hu i]
  obtain ⟨K, hK, hperiod⟩ := nonparallel_partition_periodic E p hEp hsep hsum
  have hEfin (i : T) : (periods (E i)).FiniteIndex := by
    let : K.FiniteIndex := hK
    apply AddSubgroup.finiteIndex_of_le (H := K)
    intro g hg
    exact hperiod i g hg
  have hE1 (i : T) (x : G) : E i x ≤ 1 := by
    have hh := hsum x
    change ∑ j, E j x = 1 at hh
    rw [← hh]
    exact Finset.single_le_sum (f := fun j => E j x) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hu1 (i : T) (x : G) : u i x ≤ 1 := by
    have hh := hE1 i (x + v o)
    have he : u i x ≤ E i (x + v o) := by
      have h := Finset.single_le_sum (f := fun j => u i (x + v o - v j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ o)
      simpa only [E, add_sub_cancel_right] using h
    exact he.trans hh
  have hd (i : T) : ∃ d : G → ℕ, (periods d).FiniteIndex ∧
      ∀ x, ∑ j, d (x - v j) = E i x :=
    periodic_retile_piece v (u i) (E i) (p i) (hp i) (hu i) (hEfin i) (hu1 i) (hE1 i) (fun _ => rfl)
  choose d hdf hdc using hd
  let f : G → ℕ := fun x => ∑ i, d i x
  have hf : (periods f).FiniteIndex := by
    let M : AddSubgroup G := ⨅ i, periods (d i)
    have hM : M.FiniteIndex := AddSubgroup.finiteIndex_iInf hdf
    let : M.FiniteIndex := hM
    apply AddSubgroup.finiteIndex_of_le (H := M)
    intro g hg x
    apply Finset.sum_congr rfl
    intro i hi
    exact (show M ≤ periods (d i) from iInf_le _ i) hg x
  refine ⟨f, hf, ?_⟩
  intro x
  change ∑ j, ∑ i, d i (x - v j) = 1
  rw [Finset.sum_comm]
  simp_rw [hdc]
  exact hsum x

private lemma nat_sum_one {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (hf : ∑ i, f i = 1) : ∃! i, f i = 1 := by
  classical
  have hle (i : ι) : f i ≤ 1 := by
    rw [← hf]
    exact Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hex : ∃ i, f i ≠ 0 := by
    by_contra! h
    simp only [h, Finset.sum_const_zero] at hf
    exact Nat.zero_ne_one hf
  obtain ⟨i, hi⟩ := hex
  have hi1 : f i = 1 := by have := hle i; omega
  refine ⟨i, hi1, ?_⟩
  intro j hj
  by_contra hji
  have hh := Finset.single_le_sum (f := f) (fun k _ => Nat.zero_le _)
    (show j ∈ Finset.univ.erase i by simp [hji])
  have hs := hf
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi1] at hs
  omega

private lemma complement_from_nat (F : Set G) [Fintype F] (d : G → ℕ)
    (hd : ∀ x, ∑ i : F, d (x - (i : G)) = 1) :
    AddSubgroup.IsComplement F {x | d x = 1} := by
  classical
  apply AddSubgroup.isComplement_iff_existsUnique.mpr
  intro x
  obtain ⟨i, hi, hu⟩ := nat_sum_one (fun i : F => d (x - (i : G))) (hd x)
  refine ⟨(i, ⟨x - (i : G), hi⟩), add_sub_cancel _ _, ?_⟩
  rintro ⟨j, y⟩ hjy
  change (j : G) + (y : G) = x at hjy
  have he : x - (j : G) = (y : G) := by rw [← hjy, add_sub_cancel_left]
  have hji : j = i := hu j (by change d (x - (j : G)) = 1; rw [he]; exact y.2)
  apply Prod.ext hji
  apply Subtype.ext
  change (y : G) = x - (i : G)
  rw [← hji, he]

private lemma level_set_periodic (d : G → ℕ) :
    {x | d x = 1} + ((periods d : AddSubgroup G) : Set G) = {x | d x = 1} := by
  ext x
  constructor
  · rintro ⟨y, hy, g, hg, rfl⟩
    change d (y + g) = 1
    rw [hg y]
    exact hy
  · intro hx
    exact ⟨x, hx, 0, (periods d).zero_mem, add_zero x⟩

end MathlibExt.PeriodicZ2

namespace AddSubgroup.IsComplement

open MathlibExt.PeriodicZ2

/-- Bhattacharya's Theorem 1.1: every finite translational tile of the integer plane
admits a possibly different tiling invariant under a finite-index subgroup.

The complement hypothesis ensures that `F` is nonempty. The initial tiling can be arbitrary. -/
public theorem exists_periodic_tiling
    {F C : Set (ℤ × ℤ)}
    (hF : F.Finite)
    (hFC : AddSubgroup.IsComplement F C) :
    ∃ (C' : Set (ℤ × ℤ)) (Λ' : AddSubgroup (ℤ × ℤ)),
      Λ'.FiniteIndex ∧ AddSubgroup.IsComplement F C' ∧
        C' + (Λ' : Set (ℤ × ℤ)) = C' := by
  classical
  let : Fintype F := hF.fintype
  obtain ⟨f₀, hf₀⟩ := hFC.nonempty_left
  let o : F := ⟨f₀, hf₀⟩
  let v : F → G := fun f => (f : G) - f₀
  let c : G → Bool := fun x => if x ∈ C then true else false
  have hcSet : {x | c x = true} = C := by ext x; simp [c]
  have hct : ∀ x, ∑ f : F, (c (x - (f : G))).toNat = 1 :=
    (isComplement_range_iff_sum_toNat_eq_one (fun f : F => (f : G)) Subtype.val_injective c).mp
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hcSet] using hFC)
  have hv : Function.Injective v := by
    intro f g he
    apply Subtype.ext
    have hh := congrArg (fun x : G => x + f₀) he
    simpa only [v, sub_add_cancel] using hh
  have hvo : v o = 0 := sub_self _
  have hc : AddSubgroup.IsComplement (Set.range v) {x | c x = true} := by
    apply (isComplement_range_iff_sum_toNat_eq_one v hv c).mpr
    intro x
    have h := hct (x + f₀)
    have he (f : F) : x - v f = x + f₀ - (f : G) := by dsimp [v]; abel
    simpa only [he] using h
  obtain ⟨d, hd, hdc⟩ := total_periodic_nat v hv o hvo c hc
  have hcov : ∀ x, ∑ f : F, d (x - (f : G)) = 1 := by
    intro x
    have h := hdc (x - f₀)
    have he (f : F) : x - f₀ - v f = x - (f : G) := by dsimp [v]; abel
    simpa only [he] using h
  exact ⟨{x | d x = 1}, periods d, hd,
    complement_from_nat F d hcov, level_set_periodic d⟩

end AddSubgroup.IsComplement
