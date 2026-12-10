/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import MathlibExt.GroupTheory.GroupGrowth
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.PolynomialGrowth.NilpotentByCyclicFG
import MathlibExt.GroupTheory.PolynomialGrowth.NilpotentByCyclicKronecker

/-!
# Nilpotent-by-cyclic groups of polynomial growth

Let `G` be a group with a finite generating family of polynomial growth and `φ : G → ℤ` a
surjective homomorphism whose kernel `K` is finitely generated and has a nilpotent subgroup `N` of
finite index. We show that `G` has a nilpotent subgroup of finite index. This is the last step of
the induction on the growth degree in the proofs of Gromov's theorem by B. Kleiner and by
Y. Shalom and T. Tao; the argument is J. Wolf's.

Let `t ∈ G` with `φ t = 1`.

1. A finitely generated group has only finitely many subgroups of a given finite index, so some
   power `s = t ^ c` (`c ≥ 1`) normalizes `N`.
2. *Wolf's step.* On each factor `A = γᵢ(N) / γᵢ₊₁(N)` of the lower central series of `N`, a
   finitely generated abelian group, conjugation by `s` acts by an injective endomorphism `T`.
   Polynomial growth gives, for each `a ≥ 1` and `v ∈ A`, two distinct `0`/`1` sequences `ε, ε'`
   of the same length with `∏ⱼ s^{aj} x^{εⱼ} s^{-aj} = ∏ⱼ s^{aj} x^{ε'ⱼ} s^{-aj}` (there are `2ⁿ`
   such words of length `O(n)`), that is, a relation `p (T ^ a) v = 0` with `p ≠ 0` and
   coefficients in `{-1, 0, 1}`. By Kronecker's theorem
   (`MathlibExt.GroupTheory.PolynomialGrowth.exists_pow_sub_one_pow_eq_zero`) some power of `T`
   is unipotent.
3. With `u` a common power of `s` acting unipotently on every factor, iterated commutators with
   the subgroup `N ⟨u⟩ = {n uᵏ}` descend through the factors, so `N ⟨u⟩` is nilpotent; it has
   finite index in `G`.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.exists_finiteIndex_isNilpotent_of_ker`: a group of
  polynomial growth with a surjection onto `ℤ` whose finitely generated kernel is virtually
  nilpotent is virtually nilpotent.

## References

* J. Wolf, *Growth of finitely generated solvable groups and curvature of Riemannian manifolds*,
  J. Differential Geom. 2 (1968), 421–446.
* B. Kleiner, *A new proof of Gromov's theorem on groups of polynomial growth*,
  J. Amer. Math. Soc. 23 (2010), 815–829.
* Y. Shalom and T. Tao, *A finitary version of Gromov's polynomial growth theorem*,
  Geom. Funct. Anal. 20 (2010), 1502–1547.
* T. Tao, *A proof of Gromov's theorem*, What's new (blog), 2010.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Polynomial Filter Subgroup commutatorElement

universe u

variable {G : Type u} {ι : Type*} [Group G]

/-! ### Words along an orbit -/

/-- The product `∏ⱼ s^{a j} x^{εⱼ} s^{-a j}`, computed by Horner's rule. -/
private def orbitWord (s x : G) (a : ℕ) : List Bool → G
  | [] => 1
  | e :: ε => (if e then x else 1) * (s ^ a * orbitWord s x a ε * (s ^ a)⁻¹)

/-- The polynomial `∑ⱼ εⱼ Xʲ` with `0`/`1` coefficients. -/
private noncomputable def boolPoly : List Bool → ℤ[X]
  | [] => 0
  | e :: ε => if e then 1 + X * boolPoly ε else X * boolPoly ε

private theorem wordLength_pow_le (P : Group.Generators G ι) (g : G) (n : ℕ) :
    P.wordLength (g ^ n) ≤ n * P.wordLength g := by
  induction n with
  | zero => simp [P.wordLength_one]
  | succ n ih =>
    rw [pow_succ]
    calc P.wordLength (g ^ n * g) ≤ P.wordLength (g ^ n) + P.wordLength g :=
          P.wordLength_mul_le _ _
      _ ≤ n * P.wordLength g + P.wordLength g := by omega
      _ = (n + 1) * P.wordLength g := by ring

private theorem wordLength_orbitWord_mul_le (P : Group.Generators G ι) (s x : G) (a : ℕ)
    (ε : List Bool) :
    P.wordLength (orbitWord s x a ε * s ^ (a * ε.length)) ≤
      ε.length * (P.wordLength x + a * P.wordLength s) := by
  induction ε with
  | nil => simp [orbitWord, P.wordLength_one]
  | cons e ε ih =>
    have heq : orbitWord s x a (e :: ε) * s ^ (a * (e :: ε).length) =
        (if e then x else 1) * s ^ a * (orbitWord s x a ε * s ^ (a * ε.length)) := by
      rw [List.length_cons, show a * (ε.length + 1) = a + a * ε.length by ring, pow_add]
      simp only [orbitWord, mul_assoc, inv_mul_cancel_left]
    rw [heq]
    have hx : P.wordLength (if e then x else 1) ≤ P.wordLength x := by
      split_ifs <;> simp [P.wordLength_one]
    have hs := wordLength_pow_le P s a
    calc P.wordLength ((if e then x else 1) * s ^ a * (orbitWord s x a ε * s ^ (a * ε.length)))
        ≤ P.wordLength (if e then x else 1) + P.wordLength (s ^ a) +
            P.wordLength (orbitWord s x a ε * s ^ (a * ε.length)) :=
          (P.wordLength_mul_le _ _).trans (by gcongr; exact P.wordLength_mul_le _ _)
      _ ≤ P.wordLength x + a * P.wordLength s + ε.length * (P.wordLength x + a * P.wordLength s) :=
          by gcongr
      _ = (e :: ε).length * (P.wordLength x + a * P.wordLength s) := by
          rw [List.length_cons]; ring

private theorem wordLength_orbitWord_le (P : Group.Generators G ι) (s x : G) (a : ℕ)
    (ε : List Bool) :
    P.wordLength (orbitWord s x a ε) ≤
      ε.length * (P.wordLength x + 2 * a * P.wordLength s) := by
  have h1 := wordLength_orbitWord_mul_le P s x a ε
  have h2 := wordLength_pow_le P s (a * ε.length)
  have : orbitWord s x a ε =
      orbitWord s x a ε * s ^ (a * ε.length) * (s ^ (a * ε.length))⁻¹ := by group
  rw [this]
  calc _ ≤ P.wordLength (orbitWord s x a ε * s ^ (a * ε.length)) +
        P.wordLength ((s ^ (a * ε.length))⁻¹) := P.wordLength_mul_le _ _
    _ ≤ ε.length * (P.wordLength x + a * P.wordLength s) +
        a * ε.length * P.wordLength s := by rw [P.wordLength_inv]; gcongr
    _ = _ := by ring

/-- An exponential sequence is not bounded by a polynomial. -/
private theorem not_two_pow_le (C L d : ℕ) : ¬ ∀ n : ℕ, 2 ^ n ≤ C * (L * n + 1) ^ d := by
  intro h
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  set K : ℝ := C * (L + 1) ^ d * 2 ^ d
  have hK : 0 < K + 1 := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ d / 2 ^ n < 1 / (K + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hn⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.2
  have h1 : (2 : ℝ) ^ n ≤ C * (L * n + 1) ^ d := by exact_mod_cast h n
  have h2 : (L * n + 1 : ℝ) ≤ (L + 1) * 2 * n := by nlinarith
  have h3 : (C : ℝ) * (L * n + 1) ^ d ≤ K * (n : ℝ) ^ d := by
    calc (C : ℝ) * (L * n + 1) ^ d ≤ C * ((L + 1) * 2 * n) ^ d := by gcongr
      _ = K * (n : ℝ) ^ d := by simp only [K]; rw [mul_pow, mul_pow]; ring
  have h4 : (2 : ℝ) ^ n ≤ K * (n : ℝ) ^ d := h1.trans h3
  have h5 := hn.1
  rw [div_lt_div_iff₀ (by positivity) hK, one_mul] at h5
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n, pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) d]

/-- In a group of polynomial growth, two distinct `0`/`1` sequences of the same length give the
same orbit word. -/
private theorem exists_orbitWord_eq (P : Group.Generators G ι) (hP : P.HasPolynomialGrowth)
    (s x : G) (a : ℕ) : ∃ ε ε' : List Bool, ε.length = ε'.length ∧ ε ≠ ε' ∧
      orbitWord s x a ε = orbitWord s x a ε' := by
  by_contra! hinj
  obtain ⟨hfin, C, d, hCd⟩ := hP
  set R := P.wordLength x + 2 * a * P.wordLength s
  refine not_two_pow_le C R d fun n => ?_
  have := hfin (R * n)
  let f (v : List.Vector Bool n) : {g : G // P.wordLength g ≤ R * n} :=
    ⟨orbitWord s x a v.1, by
      have := wordLength_orbitWord_le P s x a v.1
      rw [v.2] at this
      simpa [R, mul_comm] using this⟩
  have hf : Function.Injective f := by
    intro v w hvw
    by_contra hne
    exact hinj v.1 w.1 (by rw [v.2, w.2]) (fun h => hne (Subtype.ext h))
      (congrArg Subtype.val hvw)
  calc 2 ^ n = Nat.card (List.Vector Bool n) := by simp [Nat.card_eq_fintype_card]
    _ ≤ P.growth (R * n) := Nat.card_le_card_of_injective f hf
    _ ≤ C * (R * n + 1) ^ d := hCd _

private theorem boolPoly_coeff (ε : List Bool) (j : ℕ) : |(boolPoly ε).coeff j| ≤ 1 ∧
    0 ≤ (boolPoly ε).coeff j := by
  induction ε generalizing j with
  | nil => simp [boolPoly]
  | cons e ε ih =>
    cases j with
    | zero => cases e <;> simp [boolPoly]
    | succ j => cases e <;> simpa [boolPoly, coeff_one] using ih j

private theorem boolPoly_coeff_zero (e : Bool) (ε : List Bool) :
    (boolPoly (e :: ε)).coeff 0 = if e then 1 else 0 := by
  cases e <;> simp [boolPoly]

private theorem boolPoly_cons (e : Bool) (ε : List Bool) :
    boolPoly (e :: ε) = C (if e then 1 else 0) + X * boolPoly ε := by
  cases e <;> simp [boolPoly]

private theorem boolPoly_injective {ε ε' : List Bool} (hl : ε.length = ε'.length)
    (h : boolPoly ε = boolPoly ε') : ε = ε' := by
  induction ε generalizing ε' with
  | nil => cases ε' with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons e ε ih => cases ε' with
    | nil => simp at hl
    | cons e' ε' =>
      have h0 := congrArg (fun p => p.coeff 0) h
      simp only [boolPoly_coeff_zero] at h0
      have he : e = e' := by cases e <;> cases e' <;> simp_all
      subst he
      rw [boolPoly_cons, boolPoly_cons, add_right_inj] at h
      rw [ih (by simpa using hl) (mul_left_cancel₀ X_ne_zero h)]

/-! ### The subgroup `N ⟨u⟩` -/

private theorem zpow_conj_mem {N : Subgroup G} {u : G} (hu : u ∈ normalizer (N : Set G))
    (k : ℤ) {n : G} (hn : n ∈ N) : u ^ k * n * (u ^ k)⁻¹ ∈ N :=
  ((mem_normalizer_iff.mp (zpow_mem hu k)) n).mp hn

/-- The subgroup `N ⟨u⟩ = {n u^k}` generated by `N` and an element `u` normalizing `N`. -/
private def nzpow (N : Subgroup G) (u : G) (hu : u ∈ normalizer (N : Set G)) : Subgroup G where
  carrier := {g | ∃ n ∈ N, ∃ k : ℤ, g = n * u ^ k}
  one_mem' := ⟨1, N.one_mem, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨n, hn, k, rfl⟩ ⟨n', hn', k', rfl⟩
    exact ⟨n * (u ^ k * n' * (u ^ k)⁻¹), N.mul_mem hn (zpow_conj_mem hu k hn'), k + k', by
      rw [zpow_add]; group⟩
  inv_mem' := by
    rintro _ ⟨n, hn, k, rfl⟩
    exact ⟨u ^ (-k) * n⁻¹ * (u ^ (-k))⁻¹, zpow_conj_mem hu (-k) (N.inv_mem hn), -k, by group⟩

private theorem mem_nzpow {N : Subgroup G} {u : G} {hu : u ∈ normalizer (N : Set G)} {g : G} :
    g ∈ nzpow N u hu ↔ ∃ n ∈ N, ∃ k : ℤ, g = n * u ^ k :=
  Iff.rfl

private theorem le_nzpow {N : Subgroup G} {u : G} (hu : u ∈ normalizer (N : Set G)) :
    N ≤ nzpow N u hu :=
  fun n hn => ⟨n, hn, 0, by simp⟩

private theorem nzpow_le_normalizer {N S : Subgroup G} {u : G} (hu : u ∈ normalizer (N : Set G))
    (hN : N ≤ normalizer (S : Set G)) (huS : u ∈ normalizer (S : Set G)) :
    nzpow N u hu ≤ normalizer (S : Set G) := by
  rintro _ ⟨n, hn, k, rfl⟩
  exact mul_mem (hN hn) (zpow_mem huS k)

private theorem conj_mem_lowerCentralSeries {N : Subgroup G} {g : G}
    (hg : g ∈ normalizer (N : Set G)) (i : ℕ) {x : G} (hx : x ∈ N.lowerCentralSeries i) :
    g * x * g⁻¹ ∈ N.lowerCentralSeries i := by
  have hmap : N.map (MulAut.conj g).toMonoidHom ≤ N := by
    rintro _ ⟨n, hn, rfl⟩
    exact (mem_normalizer_iff.mp hg n).mp hn
  have h1 : (N.lowerCentralSeries i).map (MulAut.conj g).toMonoidHom ≤ N.lowerCentralSeries i := by
    rw [map_lowerCentralSeries]
    exact lowerCentralSeries_mono i hmap
  exact h1 ⟨x, hx, rfl⟩

private theorem normalizer_le_normalizer_lowerCentralSeries (N : Subgroup G) (i : ℕ) :
    normalizer (N : Set G) ≤ normalizer (N.lowerCentralSeries i : Set G) := by
  intro g hg
  rw [mem_normalizer_iff]
  intro x
  refine ⟨conj_mem_lowerCentralSeries hg i, fun h => ?_⟩
  have := conj_mem_lowerCentralSeries (inv_mem hg) i h
  simpa [mul_assoc] using this

/-! ### Abelian factors as finitely generated abelian groups -/

/-- A factor `A / B` with `⁅A, A⁆ ≤ B` of a finitely generated `A`, on which conjugation by `s`
acts, is modelled by a finitely generated abelian group `M` with a surjection `π` from `A` and an
endomorphism `T`. -/
private theorem exists_factor (A B : Subgroup G) (hBA : B ≤ A)
    (hnorm : ∀ x ∈ B, ∀ y ∈ A, y * x * y⁻¹ ∈ B)
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ ∈ B) (hfg : A.FG) (s : G)
    (hsA : s ∈ normalizer (A : Set G)) (hsB : s ∈ normalizer (B : Set G)) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module.Finite ℤ M) (π : G → M)
      (T : Module.End ℤ M),
      (∀ x ∈ A, ∀ y ∈ A, π (x * y) = π x + π y) ∧ (∀ x ∈ A, π x = 0 ↔ x ∈ B) ∧
      (∀ x ∈ A, π (s * x * s⁻¹) = T (π x)) ∧ (∀ v, ∃ x ∈ A, π x = v) := by
  classical
  have : (B.subgroupOf A).Normal :=
    (normal_subgroupOf_iff hBA).mpr fun x y hx hy => hnorm x hx y hy
  let cg : CommGroup (A ⧸ B.subgroupOf A) :=
    { (inferInstance : Group (A ⧸ B.subgroupOf A)) with
      mul_comm := by
        intro a b
        induction a using QuotientGroup.induction_on with | H x => ?_
        induction b using QuotientGroup.induction_on with | H y => ?_
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, mem_subgroupOf]
        have := hcomm _ (inv_mem y.2) _ (inv_mem x.2)
        convert this using 1
        simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
        group }
  have : Group.FG A := (Group.fg_iff_subgroup_fg A).mpr hfg
  have hfgQ : Group.FG (A ⧸ B.subgroupOf A) := inferInstance
  let M := Additive (A ⧸ B.subgroupOf A)
  have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr
    (AddGroup.fg_iff_mul_fg.mpr hfgQ)
  let c : A →* A :=
    { toFun := fun x => ⟨s * x * s⁻¹, (mem_normalizer_iff.mp hsA x).mp x.2⟩
      map_one' := by ext; simp
      map_mul' := by intro x y; ext; simp only [Subgroup.coe_mul]; group }
  let Tq : (A ⧸ B.subgroupOf A) →* (A ⧸ B.subgroupOf A) :=
    QuotientGroup.map _ _ c (by
      intro x hx
      simp only [Subgroup.mem_comap, mem_subgroupOf] at hx ⊢
      exact (mem_normalizer_iff.mp hsB _).mp hx)
  let T : Module.End ℤ M := (MonoidHom.toAdditive Tq).toIntLinearMap
  let π : G → M := fun x => if hx : x ∈ A then
    Additive.ofMul (QuotientGroup.mk (⟨x, hx⟩ : A) : A ⧸ B.subgroupOf A) else 0
  refine ⟨M, inferInstance, inferInstance, π, T, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hxy := mul_mem hx hy
    simp only [π, hx, hy, hxy, ↓reduceDIte]
    rw [← ofMul_mul, ← QuotientGroup.mk_mul]
    rfl
  · intro x hx
    simp only [π, hx, ↓reduceDIte]
    rw [ofMul_eq_zero, QuotientGroup.eq_one_iff, mem_subgroupOf]
  · intro x hx
    have hsx := (mem_normalizer_iff.mp hsA x).mp hx
    simp only [π, hx, hsx, ↓reduceDIte]
    rfl
  · intro v
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    refine ⟨a.1, a.2, ?_⟩
    simp only [π, a.2, ↓reduceDIte]
    rw [ha]
    rfl

section Factor

variable {M : Type u} [AddCommGroup M] {A : Subgroup G} {π : G → M}

private theorem map_one_of_mul (hmul : ∀ x ∈ A, ∀ y ∈ A, π (x * y) = π x + π y) : π 1 = 0 := by
  have := hmul 1 A.one_mem 1 A.one_mem
  rw [mul_one] at this
  simpa using this

private theorem map_inv_of_mul (hmul : ∀ x ∈ A, ∀ y ∈ A, π (x * y) = π x + π y) {x : G}
    (hx : x ∈ A) : π x⁻¹ = -π x := by
  have := hmul x hx x⁻¹ (inv_mem hx)
  rw [mul_inv_cancel, map_one_of_mul hmul] at this
  exact eq_neg_of_add_eq_zero_right this.symm

private theorem conj_pow_mem {s : G} (hsA : s ∈ normalizer (A : Set G)) (a : ℕ) {y : G}
    (hy : y ∈ A) : s ^ a * y * (s ^ a)⁻¹ ∈ A :=
  (mem_normalizer_iff.mp (pow_mem hsA a) y).mp hy

private theorem map_conj_pow {s : G} (hsA : s ∈ normalizer (A : Set G)) {T : Module.End ℤ M}
    (hT : ∀ x ∈ A, π (s * x * s⁻¹) = T (π x)) (a : ℕ) {y : G} (hy : y ∈ A) :
    π (s ^ a * y * (s ^ a)⁻¹) = (T ^ a) (π y) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : s ^ (a + 1) * y * (s ^ (a + 1))⁻¹ = s * (s ^ a * y * (s ^ a)⁻¹) * s⁻¹ := by group
    rw [h, hT _ (conj_pow_mem hsA a hy), ih, pow_succ', mul_apply_eq_comp]

private theorem orbitWord_mem {s : G} (hsA : s ∈ normalizer (A : Set G)) {x : G} (hx : x ∈ A)
    (a : ℕ) (ε : List Bool) : orbitWord s x a ε ∈ A := by
  induction ε with
  | nil => exact A.one_mem
  | cons e ε ih =>
    refine mul_mem ?_ (conj_pow_mem hsA a ih)
    split_ifs
    exacts [hx, A.one_mem]

private theorem map_orbitWord {s : G} (hsA : s ∈ normalizer (A : Set G)) {T : Module.End ℤ M}
    (hmul : ∀ x ∈ A, ∀ y ∈ A, π (x * y) = π x + π y)
    (hT : ∀ x ∈ A, π (s * x * s⁻¹) = T (π x)) {x : G} (hx : x ∈ A) (a : ℕ) (ε : List Bool) :
    π (orbitWord s x a ε) = aeval (T ^ a) (boolPoly ε) (π x) := by
  induction ε with
  | nil => simp [orbitWord, boolPoly, map_one_of_mul hmul]
  | cons e ε ih =>
    have hW := orbitWord_mem hsA hx a ε
    have he : (if e then x else 1) ∈ A := by split_ifs; exacts [hx, A.one_mem]
    rw [orbitWord, hmul _ he _ (conj_pow_mem hsA a hW), map_conj_pow hsA hT a hW, ih]
    cases e <;> simp [boolPoly, map_one_of_mul hmul]

/-- In a group of polynomial growth, the orbit of `π x` under `T` satisfies, for each `a ≥ 1`, a
nontrivial relation with coefficients in `{-1, 0, 1}` along the powers of `T ^ a`. -/
private theorem exists_aeval_eq_zero (P : Group.Generators G ι) (hP : P.HasPolynomialGrowth)
    {s : G} (hsA : s ∈ normalizer (A : Set G)) {T : Module.End ℤ M}
    (hmul : ∀ x ∈ A, ∀ y ∈ A, π (x * y) = π x + π y)
    (hT : ∀ x ∈ A, π (s * x * s⁻¹) = T (π x)) (a : ℕ) {x : G} (hx : x ∈ A) :
    ∃ p : ℤ[X], p ≠ 0 ∧ (∀ j, |p.coeff j| ≤ 1) ∧ aeval (T ^ a) p (π x) = 0 := by
  obtain ⟨ε, ε', hl, hne, heq⟩ := exists_orbitWord_eq P hP s x a
  refine ⟨boolPoly ε - boolPoly ε', sub_ne_zero.mpr fun h => hne (boolPoly_injective hl h),
    fun j => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := boolPoly_coeff ε j
    obtain ⟨h3, h4⟩ := boolPoly_coeff ε' j
    rw [coeff_sub, abs_le]
    rw [abs_le] at h1 h3
    constructor <;> linarith
  · rw [map_sub, LinearMap.sub_apply, ← map_orbitWord hsA hmul hT hx,
      ← map_orbitWord hsA hmul hT hx, heq, sub_self]

end Factor

/-! ### Unipotent endomorphisms -/

private theorem sub_pow_apply_sub_pow_apply {M : Type*} [AddCommGroup M] (U : Module.End ℤ M)
    (r j : ℕ) {w : M} (hw : ((U - 1) ^ (r + 1)) w = 0) : ((U - 1) ^ r) (w - (U ^ j) w) = 0 := by
  have hc : Commute ((U - 1) ^ r) (∑ i ∈ Finset.range j, U ^ i) :=
    Commute.sum_right _ _ _ fun i _ =>
      (((Commute.refl U).sub_left (Commute.one_left U)).pow_pow r i)
  have hg : U ^ j - 1 = (∑ i ∈ Finset.range j, U ^ i) * (U - 1) := (geom_sum_mul U j).symm
  have : w - (U ^ j) w = -((U ^ j - 1) w) := by simp
  rw [this, map_neg, hg, ← mul_apply_eq_comp, ← mul_assoc, hc.eq, mul_assoc,
    ← pow_succ, mul_apply_eq_comp, hw, map_zero, neg_zero]

private theorem sub_pow_apply_sub {M : Type*} [AddCommGroup M] (U : Module.End ℤ M)
    (hU : Function.Injective U) (r j : ℕ) {w y : M} (hy : (U ^ j) y = w)
    (hw : ((U - 1) ^ (r + 1)) w = 0) : ((U - 1) ^ r) (w - y) = 0 := by
  have hinj : Function.Injective (U ^ j) := by
    rw [FunLike.coe_pow_eq_iterate]; exact hU.iterate j
  apply hinj
  have hc : Commute (U ^ j) ((U - 1) ^ r) :=
    ((Commute.refl U).sub_right (Commute.one_right U)).pow_pow j r
  rw [map_zero, ← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, map_sub, hy]
  have := sub_pow_apply_sub_pow_apply U r j hw
  rw [show (U ^ j) w - w = -(w - (U ^ j) w) by abel, map_neg, this, neg_zero]

private theorem pow_mul_sub_one_pow_eq_zero {M : Type*} [AddCommGroup M] (T : Module.End ℤ M)
    {b m : ℕ} (h : (T ^ b - 1) ^ m = 0) (q : ℕ) : (T ^ (b * q) - 1) ^ m = 0 := by
  have hg : T ^ (b * q) - 1 = (∑ i ∈ Finset.range q, (T ^ b) ^ i) * (T ^ b - 1) := by
    rw [geom_sum_mul, pow_mul]
  have hc : Commute (∑ i ∈ Finset.range q, (T ^ b) ^ i) (T ^ b - 1) :=
    Commute.sum_left _ _ _ fun i _ =>
      ((Commute.refl (T ^ b)).sub_right (Commute.one_right _)).pow_left i
  rw [hg, hc.mul_pow, h, mul_zero]

/-! ### A unipotent action on each factor gives nilpotency -/

/-- The elements `x ∈ A` with `f (π x) = 0`. -/
private def kerSub (A : Subgroup G) {M : Type u} [AddCommGroup M] (π : G → M)
    (hmul : ∀ x ∈ A, ∀ y ∈ A, π (x * y) = π x + π y) (f : Module.End ℤ M) : Subgroup G where
  carrier := {x | x ∈ A ∧ f (π x) = 0}
  one_mem' := ⟨A.one_mem, by rw [map_one_of_mul hmul, map_zero]⟩
  mul_mem' {x y} hx hy :=
    ⟨mul_mem hx.1 hy.1, by rw [hmul _ hx.1 _ hy.1, map_add, hx.2, hy.2, add_zero]⟩
  inv_mem' {x} hx := ⟨inv_mem hx.1, by rw [map_inv_of_mul hmul hx.1, map_neg, hx.2, neg_zero]⟩

private theorem iterate_commutator_le {N A B : Subgroup G} {u : G}
    (hu : u ∈ normalizer (N : Set G)) (hLA : nzpow N u hu ≤ normalizer (A : Set G))
    {M : Type u} [AddCommGroup M] {π : G → M} {U : Module.End ℤ M}
    (hUinj : Function.Injective U) (hmul : ∀ x ∈ A, ∀ y ∈ A, π (x * y) = π x + π y)
    (hker : ∀ x ∈ A, π x = 0 → x ∈ B) (hU : ∀ x ∈ A, π (u * x * u⁻¹) = U (π x))
    (hN : ∀ n ∈ N, ∀ x ∈ A, π (n * x * n⁻¹) = π x) {m : ℕ} (hm : (U - 1) ^ m = 0) :
    (fun Y => ⁅Y, nzpow N u hu⁆)^[m] A ≤ B := by
  set L := nzpow N u hu
  have huL : u ∈ L := ⟨1, N.one_mem, 1, by simp⟩
  have huA : u ∈ normalizer (A : Set G) := hLA huL
  have hstep : ∀ r, ⁅kerSub A π hmul ((U - 1) ^ (r + 1)), L⁆ ≤
      kerSub A π hmul ((U - 1) ^ r) := by
    intro r
    rw [commutator_le]
    rintro x ⟨hxA, hx⟩ l ⟨n, hn, k, rfl⟩
    have hnA := hLA (le_nzpow hu hn)
    set z := u ^ k * x * (u ^ k)⁻¹ with hz
    have hzA : z ∈ A := (mem_normalizer_iff.mp (zpow_mem huA k) x).mp hxA
    have hnz : n * z⁻¹ * n⁻¹ ∈ A := (mem_normalizer_iff.mp hnA _).mp (inv_mem hzA)
    have heq : ⁅x, n * u ^ k⁆ = x * (n * z⁻¹ * n⁻¹) := by
      rw [hz, commutatorElement_def]; group
    rw [heq]
    refine ⟨mul_mem hxA hnz, ?_⟩
    rw [hmul _ hxA _ hnz, hN n hn _ (inv_mem hzA), map_inv_of_mul hmul hzA, ← sub_eq_add_neg]
    cases k with
    | ofNat j =>
      have : π z = (U ^ j) (π x) := by
        rw [hz, Int.ofNat_eq_natCast, zpow_natCast]
        exact map_conj_pow huA hU j hxA
      rw [this]
      exact sub_pow_apply_sub_pow_apply U r j hx
    | negSucc j =>
      have hzA' := hzA
      rw [hz, zpow_negSucc, inv_inv] at hzA'
      have : (U ^ (j + 1)) (π z) = π x := by
        rw [← map_conj_pow huA hU (j + 1) hzA, hz, zpow_negSucc]
        congr 1
        group
      exact sub_pow_apply_sub U hUinj r (j + 1) this hx
  have hchain : ∀ j, j ≤ m →
      (fun Y => ⁅Y, L⁆)^[j] A ≤ kerSub A π hmul ((U - 1) ^ (m - j)) := by
    intro j
    induction j with
    | zero => intro _ x hx; exact ⟨hx, by simp [hm]⟩
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply']
      have := hstep (m - (j + 1))
      rw [show m - (j + 1) + 1 = m - j by omega] at this
      exact (commutator_mono (ih (by omega)) le_rfl).trans this
  intro x hx
  obtain ⟨hxA, h0⟩ := hchain m le_rfl hx
  exact hker x hxA (by simpa using h0)

/-- **Wolf's step on one factor.** Some power of `s` acts unipotently on the factor
`γᵢ(N) / γᵢ₊₁(N)` of the lower central series. -/
private theorem exists_factor_unipotent (P : Group.Generators G ι) (hP : P.HasPolynomialGrowth)
    {N : Subgroup G} (hNfg : N.FG) (hNnil : Group.IsNilpotent N) {s : G}
    (hs : s ∈ normalizer (N : Set G)) (i : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ e : ℕ, b ∣ e →
      ∃ m : ℕ, (fun Y => ⁅Y, nzpow N (s ^ e) (pow_mem hs e)⁆)^[m] (N.lowerCentralSeries i) ≤
        N.lowerCentralSeries (i + 1) := by
  set A := N.lowerCentralSeries i
  set B := N.lowerCentralSeries (i + 1)
  have hBdef : B = ⁅A, N⁆ := lowerCentralSeries_succ N i
  have hAN : A ≤ N := lowerCentralSeries_le_self N i
  have hBA : B ≤ A := lowerCentralSeries_antitone N (Nat.le_succ i)
  have hNB : N ≤ normalizer (B : Set G) := self_le_normalizer_lowerCentralSeries N (i + 1)
  have hNA : N ≤ normalizer (A : Set G) := self_le_normalizer_lowerCentralSeries N i
  have hsA := normalizer_le_normalizer_lowerCentralSeries N i hs
  have hsB := normalizer_le_normalizer_lowerCentralSeries N (i + 1) hs
  obtain ⟨M, _, _, π, T, hmul, hker, hT, hsurj⟩ := exists_factor A B hBA
    (fun x hx y hy => (mem_normalizer_iff.mp (hNB (hAN hy)) x).mp hx)
    (fun x hx y hy => hBdef ▸ commutator_mem_commutator hx (hAN hy))
    (lowerCentralSeries_fg hNfg hNnil i) s hsA hsB
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := hsurj v
    rw [← hT x hx, hker _ ((mem_normalizer_iff.mp hsA x).mp hx)] at hv
    exact (hker x hx).mpr ((mem_normalizer_iff.mp hsB x).mpr hv)
  obtain ⟨b, hb, m, hm⟩ := exists_pow_sub_one_pow_eq_zero T hTinj fun a _ v => by
    obtain ⟨x, hx, rfl⟩ := hsurj v
    exact exists_aeval_eq_zero P hP hsA hmul hT a hx
  refine ⟨b, hb, ?_⟩
  rintro _ ⟨q, rfl⟩
  refine ⟨m, iterate_commutator_le (pow_mem hs (b * q))
    (nzpow_le_normalizer _ hNA (pow_mem hsA (b * q))) ?_ hmul (fun x hx h => (hker x hx).mp h)
    (fun x hx => map_conj_pow hsA hT (b * q) hx) ?_ (pow_mul_sub_one_pow_eq_zero T hm q)⟩
  · rw [FunLike.coe_pow_eq_iterate]
    exact hTinj.iterate _
  · intro n hn x hx
    have hc : ⁅n, x⁆ ∈ B := by
      rw [hBdef, commutator_comm]
      exact commutator_mem_commutator hn hx
    have : n * x * n⁻¹ = ⁅n, x⁆ * x := by rw [commutatorElement_def]; group
    rw [this, hmul _ (hBA hc) _ hx, (hker _ (hBA hc)).mpr hc, zero_add]

/-- **Wolf's step.** If `N` is a finitely generated nilpotent subgroup of a group of polynomial
growth and `s` normalizes `N`, then iterated commutators with `N ⟨sᵉ⟩` eventually kill `N`, for
some `e ≥ 1`. -/
private theorem exists_iterate_eq_bot (P : Group.Generators G ι) (hP : P.HasPolynomialGrowth)
    {N : Subgroup G} (hNfg : N.FG) (hNnil : Group.IsNilpotent N) {s : G}
    (hs : s ∈ normalizer (N : Set G)) :
    ∃ e : ℕ, 0 < e ∧ ∃ m : ℕ, (fun Y => ⁅Y, nzpow N (s ^ e) (pow_mem hs e)⁆)^[m] N = ⊥ := by
  obtain ⟨c, hc⟩ := (isNilpotent_iff_lowerCentralSeries N).mp hNnil
  choose b hb hbm using exists_factor_unipotent P hP hNfg hNnil hs
  set e := ∏ i ∈ Finset.range c, b i
  have he : 0 < e := Finset.prod_pos fun i _ => hb i
  set D := fun Y : Subgroup G => ⁅Y, nzpow N (s ^ e) (pow_mem hs e)⁆
  have hex : ∀ i, ∃ m : ℕ, i < c → D^[m] (N.lowerCentralSeries i) ≤
      N.lowerCentralSeries (i + 1) := fun i => by
    by_cases hi : i < c
    · obtain ⟨m, hm⟩ := hbm i e (Finset.dvd_prod_of_mem b (Finset.mem_range.mpr hi))
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose m hm using hex
  refine ⟨e, he, ∑ i ∈ Finset.range c, m i, ?_⟩
  have hmono : Monotone D := fun X Y h => commutator_mono h le_rfl
  have key : ∀ i ≤ c, D^[∑ j ∈ Finset.range i, m j] N ≤ N.lowerCentralSeries i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Finset.sum_range_succ, add_comm, Function.iterate_add_apply]
      exact (hmono.iterate (m i) (ih (by omega))).trans (hm i (by omega))
  exact le_bot_iff.mp (hc ▸ key c le_rfl)

/-! ### Assembly -/

/-- If `N` is a subgroup of `ker φ` and `u` normalizes `N` with `φ u ≠ 1`, then the commutator
subgroup of `N ⟨u⟩` lies in `N`. -/
private theorem commutator_nzpow_le {N : Subgroup G} {u : G} (hu : u ∈ normalizer (N : Set G))
    (φ : G →* Multiplicative ℤ) (hN : N ≤ φ.ker) (hφu : ∀ k : ℤ, φ u ^ k = 1 → k = 0) :
    ⁅nzpow N u hu, nzpow N u hu⁆ ≤ N := by
  rw [commutator_le]
  intro x hx y hy
  have hmem : ⁅x, y⁆ ∈ nzpow N u hu := by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  obtain ⟨n, hn, k, hk⟩ := hmem
  have h1 : φ ⁅x, y⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  rw [hk, map_mul, map_zpow, hN hn, one_mul] at h1
  rw [hk, hφu k h1, zpow_zero, mul_one]
  exact hn

/-- **Nilpotent-by-cyclic groups of polynomial growth.** Let `G` be a group with a finite
generating family of polynomial growth, and let `φ : G → ℤ` be a surjective homomorphism whose
kernel is finitely generated and has a nilpotent subgroup of finite index. Then `G` has a
nilpotent subgroup of finite index. -/
theorem exists_finiteIndex_isNilpotent_of_ker {G ι : Type*} [Group G] [Finite ι]
    (P : Group.Generators G ι) (hP : P.HasPolynomialGrowth)
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) [Group.FG φ.ker]
    (hK : ∃ N : Subgroup φ.ker, N.FiniteIndex ∧ Group.IsNilpotent N) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
  classical
  obtain ⟨N0, hN0fi, hN0nil⟩ := hK
  obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
  -- a power of `t` normalizes `N0`
  let f : ℕ → Subgroup φ.ker := fun j =>
    N0.map ((MulAut.conjNormal (H := φ.ker) (t ^ j) : φ.ker ≃* φ.ker) : φ.ker →* φ.ker)
  have hfS : ∀ j, f j ∈ {H : Subgroup φ.ker | H.index = N0.index} := fun j =>
    index_map_equiv N0 (MulAut.conjNormal (t ^ j))
  obtain ⟨i, j, hij, hfij⟩ :=
    (finite_setOf_index_eq (FiniteIndex.index_ne_zero (H := N0))).exists_lt_map_eq_of_forall_mem hfS
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hij
  set NG : Subgroup G := N0.map φ.ker.subtype
  have hconj : ∀ (a b : ℕ), f a ≤ f b → ∀ n : φ.ker, n ∈ N0 →
      ∃ n' : φ.ker, n' ∈ N0 ∧ t ^ a * (n : G) * (t ^ a)⁻¹ = t ^ b * (n' : G) * (t ^ b)⁻¹ := by
    intro a b hab n hn
    obtain ⟨n', hn', he⟩ := hab ⟨n, hn, rfl⟩
    refine ⟨n', hn', ?_⟩
    have := congrArg Subtype.val he
    simp only [MonoidHom.coe_ofClass, MulAut.conjNormal_apply] at this
    exact this.symm
  have hcancel : ∀ {X Y : G}, t ^ i * X * (t ^ i)⁻¹ = t ^ i * Y * (t ^ i)⁻¹ → X = Y :=
    fun h => mul_left_cancel (mul_right_cancel h)
  have hsplit : ∀ X : G, t ^ (i + c + 1) * X * (t ^ (i + c + 1))⁻¹ =
      t ^ i * (t ^ (c + 1) * X * (t ^ (c + 1))⁻¹) * (t ^ i)⁻¹ := fun X => by
    rw [show i + c + 1 = i + (c + 1) by ring, pow_add]; group
  have hs : t ^ (c + 1) ∈ normalizer (NG : Set G) := by
    rw [mem_normalizer_iff]
    intro g
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨n', hn', he⟩ := hconj (i + c + 1) i hfij.ge n hn
      rw [hsplit] at he
      exact ⟨n', hn', (hcancel he).symm⟩
    · rintro ⟨n, hn, hng⟩
      obtain ⟨n', hn', he⟩ := hconj i (i + c + 1) hfij.le n hn
      change (n : G) = _ at hng
      rw [hsplit, hng] at he
      have := hcancel he
      have : g = n' := mul_left_cancel (mul_right_cancel this)
      exact ⟨n', hn', this.symm⟩
  -- `NG` is finitely generated and nilpotent
  have hNGfg : NG.FG := by
    rw [← Group.fg_iff_subgroup_fg]
    let e := N0.equivMapOfInjective φ.ker.subtype φ.ker.subtype_injective
    exact Group.fg_of_surjective (f := (e : N0 →* NG)) e.surjective
  have hNGnil : Group.IsNilpotent NG := by
    obtain ⟨n, hn⟩ := (isNilpotent_iff_lowerCentralSeries N0).mp hN0nil
    refine (isNilpotent_iff_lowerCentralSeries NG).mpr ⟨n, ?_⟩
    rw [← map_lowerCentralSeries, hn, Subgroup.map_bot]
  have hNGK : NG ≤ φ.ker := by
    rintro _ ⟨n, -, rfl⟩
    exact n.2
  -- Wolf's step
  set s := t ^ (c + 1)
  obtain ⟨e, he, m, hm⟩ := exists_iterate_eq_bot P hP hNGfg hNGnil hs
  set u := s ^ e
  have hu : u ∈ normalizer (NG : Set G) := pow_mem hs e
  set L := nzpow NG u hu
  set E := (c + 1) * e
  have hE : 0 < E := Nat.mul_pos c.succ_pos he
  have hut : u = t ^ E := by simp only [u, s, E, ← pow_mul]
  have hφu : φ u = Multiplicative.ofAdd (E : ℤ) := by
    rw [hut, map_pow, ht, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  refine ⟨L, ?_, ?_⟩
  · -- finite index
    have hsurj : Function.Surjective fun p : Fin E × (φ.ker ⧸ N0) =>
        (QuotientGroup.mk (t ^ (p.1 : ℕ) * ((Quotient.out p.2 : φ.ker) : G)) : G ⧸ L) := by
      intro gq
      induction gq using QuotientGroup.induction_on with | H g => ?_
      set a := Multiplicative.toAdd (φ g)
      have hEz : (0 : ℤ) < E := by exact_mod_cast hE
      have hr0 : 0 ≤ a % E := Int.emod_nonneg a hEz.ne'
      have hrE : a % E < E := Int.emod_lt_of_pos a hEz
      set r := (a % E).toNat
      have hr : (r : ℤ) = a % E := Int.toNat_of_nonneg hr0
      have hrlt : r < E := by omega
      set q := a / E
      set y := (t ^ r)⁻¹ * g * (u ^ q)⁻¹
      have hy : y ∈ φ.ker := by
        rw [MonoidHom.mem_ker]
        apply Multiplicative.toAdd.injective
        simp only [y, map_mul, map_inv, map_zpow, map_pow, ht, hφu, toAdd_mul, toAdd_inv,
          toAdd_pow, toAdd_zpow, toAdd_ofAdd, toAdd_one]
        have := Int.emod_add_ediv_mul a E
        rw [← hr] at this
        simp only [a, q, nsmul_eq_mul, smul_eq_mul, mul_one] at this ⊢
        linarith
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N0 (⟨y, hy⟩ : φ.ker)
      refine ⟨(⟨r, hrlt⟩, (QuotientGroup.mk (⟨y, hy⟩ : φ.ker) : φ.ker ⧸ N0)), ?_⟩
      simp only
      rw [QuotientGroup.eq, hh]
      refine ⟨((h : φ.ker) : G)⁻¹, inv_mem ⟨h, h.2, rfl⟩, q, ?_⟩
      simp only [Subgroup.coe_mul, y]
      group
    have : Finite (G ⧸ L) := Finite.of_surjective _ hsurj
    exact finiteIndex_of_finite_quotient
  · -- nilpotent
    refine (isNilpotent_iff_lowerCentralSeries L).mpr ⟨m + 1, le_bot_iff.mp ?_⟩
    have hφu' : ∀ k : ℤ, φ u ^ k = 1 → k = 0 := by
      intro k hk
      rw [hφu, ← ofAdd_zsmul, ofAdd_eq_one, smul_eq_mul] at hk
      have : (E : ℤ) ≠ 0 := by exact_mod_cast hE.ne'
      exact (mul_eq_zero.mp hk).resolve_right this
    have key : ∀ k, L.lowerCentralSeries (k + 1) ≤
        (fun Y => ⁅Y, nzpow NG u hu⁆)^[k] NG := by
      intro k
      induction k with
      | zero =>
        rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
        exact commutator_nzpow_le hu φ hNGK hφu'
      | succ k ih =>
        rw [lowerCentralSeries_succ, Function.iterate_succ_apply']
        exact commutator_mono ih le_rfl
    exact (key m).trans hm.le

end MathlibExt.GroupTheory.PolynomialGrowth
