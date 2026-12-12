/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-!
# The Čech complex of a module on a finite family of ring elements

Let `R` be a commutative ring, `x : ι → R` a family of elements indexed by a linearly ordered
type and `N` an `R`-module. For a finite set `S ⊆ ι` write `x_S = ∏ v ∈ S, x v` and `N_{x_S}`
for the localization of `N` inverting `x_S`. The Čech cochains of `N` are the families
`c = (c_S)_S` with `c_S ∈ N_{x_S}`, one for every finite `S ⊆ ι`; the degree of the component
`c_S` is the number of elements of `S`. The Čech differential is
`(d c)_T = ∑_{v ∈ T} (-1)^{#{w ∈ T | w < v}} c_{T \ {v}}`, where each `c_{T \ {v}}` is mapped
to `N_{x_T}` by the localization map.

We only use the vanishing of the cohomology of this complex in a single degree, which we state
elementwise (`IsCechAcyclicAt`), and prove:

* `MathlibExt.RingTheory.CechComplex.d_d`: `d ∘ d = 0`;
* `MathlibExt.RingTheory.CechComplex.IsCechAcyclicAt.eq_zero_of_forall_smul_eq_zero`: if the
  cohomology vanishes in degree `0`, no nonzero element of `N` is killed by every `x v`;
* `MathlibExt.RingTheory.CechComplex.IsCechAcyclicAt.quotSMulTop`: if `r` is `N`-regular and the
  cohomology of `N` vanishes in degrees `i` and `i + 1`, the cohomology of `N / r N` vanishes in
  degree `i` (a piece of the long exact cohomology sequence of `0 → N → N → N / r N → 0`).

To keep every localization map available, `N_{x_S}` is realized as the localization of `N` at the
submonoid of divisors of powers of `x_S`, which has the same localization as the powers of `x_S`
and grows with `S`.

## References

* W. Bruns, J. Herzog, *Cohen–Macaulay Rings*, revised ed., Cambridge Stud. Adv. Math. 39,
  Cambridge University Press, 1998, Chapter 3 (the Čech complex and local cohomology).
-/

@[expose] public section

namespace MathlibExt.RingTheory.CechComplex

open LocalizedModule Pointwise

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]

section Sign

/-- **Čech sign.** For an element `v` and a finite set `T` of a linearly ordered type, the sign
`(-1)^k ∈ ℤ`, where `k` is the number of elements of `T` smaller than `v`. -/
def sign (v : ι) (T : Finset ι) : ℤ :=
  (-1) ^ (T.filter (· < v)).card

/-- Removing `u ∈ T` changes the Čech sign of `w` by `-1` exactly when `u < w`. -/
theorem sign_erase {u w : ι} {T : Finset ι} (hu : u ∈ T) :
    sign w (T.erase u) = if u < w then -sign w T else sign w T := by
  unfold sign
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, h⟩)]
    have hpos : 0 < (T.filter (· < w)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hpos
    rw [hk]
    simp [pow_succ]
  · rw [Finset.erase_eq_of_notMem]
    simp [h]

end Sign

section Complex

variable (x : ι → R)

/-- **Čech submonoid.** For a family `x : ι → R` of elements of a commutative ring and a finite
set `S ⊆ ι`, the submonoid of `R` of the divisors of the powers of `x_S = ∏ v ∈ S, x v`.
Localizing at it is localizing at `x_S`. -/
def submonoid (S : Finset ι) : Submonoid R where
  carrier := {r | ∃ t : ℕ, r ∣ (∏ v ∈ S, x v) ^ t}
  mul_mem' := by
    rintro a b ⟨t, ht⟩ ⟨u, hu⟩
    exact ⟨t + u, pow_add (∏ v ∈ S, x v) t u ▸ mul_dvd_mul ht hu⟩
  one_mem' := ⟨0, by simp⟩

omit [LinearOrder ι] in
/-- Every power of `x_S = ∏ v ∈ S, x v` lies in the Čech submonoid of `S`. -/
theorem pow_mem_submonoid (S : Finset ι) (t : ℕ) : (∏ v ∈ S, x v) ^ t ∈ submonoid x S :=
  ⟨t, dvd_rfl⟩

omit [LinearOrder ι] in
/-- The Čech submonoid grows with the set: `S ⊆ T` gives `submonoid x S ≤ submonoid x T`. -/
theorem submonoid_mono {S T : Finset ι} (h : S ⊆ T) : submonoid x S ≤ submonoid x T :=
  fun _ ⟨t, ht⟩ => ⟨t, ht.trans (pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ h) t)⟩

omit [LinearOrder ι] in
/-- Every element of the Čech submonoid of `∅` (a divisor of `1`) is a unit. -/
theorem submonoid_empty_le_isUnit {r : R} (hr : r ∈ submonoid x ∅) : IsUnit r := by
  obtain ⟨t, ht⟩ := hr
  simpa using isUnit_of_dvd_one (by simpa using ht)

variable (N : Type*) [AddCommGroup N] [Module R N]

/-- **Localization map of the Čech complex.** For finite sets `S ⊆ T`, the `R`-linear map
`N_{x_S} → N_{x_T}` sending `n / s` to `n / s`. -/
noncomputable def restrict {S T : Finset ι} (h : S ⊆ T) :
    LocalizedModule (submonoid x S) N →ₗ[R] LocalizedModule (submonoid x T) N :=
  LocalizedModule.liftOfLE _ _ (submonoid_mono x h)

omit [LinearOrder ι] in
/-- The localization map sends the fraction `n / s` to the fraction `n / s`. -/
theorem restrict_mk {S T : Finset ι} (h : S ⊆ T) (n : N) (s : submonoid x S) :
    restrict x N h (mk n s) = mk n ⟨s.1, submonoid_mono x h s.2⟩ := by
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk_eq_mk', restrict,
    LocalizedModule.liftOfLE, IsLocalizedModule.liftOfLE_mk']

omit [LinearOrder ι] in
/-- Localization maps compose: `N_{x_S} → N_{x_T} → N_{x_U}` is `N_{x_S} → N_{x_U}`. -/
theorem restrict_restrict {S T U : Finset ι} (h₁ : S ⊆ T) (h₂ : T ⊆ U)
    (y : LocalizedModule (submonoid x S) N) :
    restrict x N h₂ (restrict x N h₁ y) = restrict x N (h₁.trans h₂) y := by
  induction y using LocalizedModule.induction_on with
  | h n s => simp [restrict_mk]

/-- **Čech cochains.** The families `c = (c_S)_S`, indexed by the finite sets `S ⊆ ι`, with
`c_S` in the localization of `N` at `x_S = ∏ v ∈ S, x v`. -/
abbrev Cochain : Type _ :=
  (S : Finset ι) → LocalizedModule (submonoid x S) N

omit [LinearOrder ι] in
/-- Transport of a cochain component along an equality `S = S'` of index sets commutes with
the localization maps into `N_{x_T}`. -/
theorem restrict_congr (c : Cochain x N) {S S' T : Finset ι} (e : S = S') (h : S ⊆ T)
    (h' : S' ⊆ T) : restrict x N h (c S) = restrict x N h' (c S') := by
  subst e
  rfl

/-- **Čech differential.** The `R`-linear map on Čech cochains given by
`(d c)_T = ∑_{v ∈ T} (-1)^{#{w ∈ T | w < v}} c_{T \ {v}}`, each `c_{T \ {v}}` mapped to the
localization at `x_T` by `restrict`. -/
noncomputable def d : Cochain x N →ₗ[R] Cochain x N :=
  LinearMap.pi fun T => ∑ v ∈ T, (sign v T : R) •
    (restrict x N (Finset.erase_subset v T)).comp (LinearMap.proj (T.erase v))

/-- The component of the Čech differential at `T`. -/
theorem d_apply (c : Cochain x N) (T : Finset ι) :
    d x N c T =
      ∑ v ∈ T, (sign v T : R) • restrict x N (Finset.erase_subset v T) (c (T.erase v)) := by
  simp [d]

/-- **`d ∘ d = 0`** for the Čech differential. -/
theorem d_d (c : Cochain x N) : d x N (d x N c) = 0 := by
  funext T
  classical
  let G : Finset ι → LocalizedModule (submonoid x T) N := fun S =>
    if h : S ⊆ T then restrict x N h (c S) else 0
  have key :=
    Combinatorics.RationalSimplicialHomologyShared.sum_sum_neg_one_pow_smul_eq_zero (R := R) T G
  rw [d_apply, Pi.zero_apply, ← key]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [d_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : (T.erase u).erase w ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  rw [map_smul, restrict_restrict, smul_smul]
  simp only [G, dite_eq_left h, sign, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- A cochain concentrated in degree `i` has its differential concentrated in degree `i + 1`. -/
theorem d_apply_eq_zero_of_card {c : Cochain x N} {i : ℕ} (hc : ∀ S, S.card ≠ i → c S = 0)
    {T : Finset ι} (hT : T.card ≠ i + 1) : d x N c T = 0 := by
  rw [d_apply]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hcard := Finset.card_erase_of_mem hv
  have hT1 : T.card ≠ 0 := Finset.card_ne_zero.mpr ⟨v, hv⟩
  rw [hc _ (by omega)]
  simp

/-- **Vanishing of Čech cohomology in one degree.** The Čech cohomology of the `R`-module `N`
on the family `x` vanishes in degree `i` when every Čech cocycle concentrated in degree `i` (a
cochain `c` with `c_S = 0` unless `S` has `i` elements, and `d c = 0`) is the differential of a
cochain concentrated in degree `i - 1` (a cochain `b` with `b_S = 0` unless `S` has `i - 1`
elements; for `i = 0` this forces `b = 0`, so the condition says that `c = 0`). -/
def IsCechAcyclicAt (i : ℕ) : Prop :=
  ∀ c : Cochain x N, (∀ S, S.card ≠ i → c S = 0) → d x N c = 0 →
    ∃ b : Cochain x N, (∀ S, S.card + 1 ≠ i → b S = 0) ∧ d x N b = c

variable {x N}

/-- **Degree zero.** If the Čech cohomology of `N` on `x` vanishes in degree `0`, then the only
element of `N` killed by every `x v` is `0`. -/
theorem IsCechAcyclicAt.eq_zero_of_forall_smul_eq_zero (h : IsCechAcyclicAt x N 0) {n : N}
    (hn : ∀ v, x v • n = 0) : n = 0 := by
  classical
  let c : Cochain x N := Pi.single ∅ (mk n 1)
  have hc : ∀ S, S.card ≠ 0 → c S = 0 := fun S hS =>
    Pi.single_eq_of_ne (Finset.card_ne_zero.mp hS).ne_empty _
  have hdc : d x N c = 0 := by
    funext T
    rw [d_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun v hv => ?_
    by_cases hT : T.erase v = ∅
    · have hTv : T = {v} := by
        rw [← Finset.insert_erase hv, hT]
        rfl
      subst hTv
      have hmem : x v ∈ submonoid x {v} := ⟨1, by simp⟩
      have : restrict x N (Finset.erase_subset v {v}) (c (({v} : Finset ι).erase v)) = 0 := by
        rw [restrict_congr x N c hT _ (Finset.empty_subset _)]
        simp only [c, Pi.single_eq_same, restrict_mk]
        rw [← mk_cancel_common_left ⟨x v, hmem⟩, Submonoid.mk_smul, hn v, zero_mk]
      rw [this]
      simp
    · rw [show c (T.erase v) = 0 from Pi.single_eq_of_ne hT _]
      simp
  obtain ⟨b, hb, hbc⟩ := h c hc hdc
  have hb0 : b = 0 := funext fun S => hb S (Nat.succ_ne_zero _)
  have h0 : (mk n 1 : LocalizedModule (submonoid x ∅) N) = 0 := by
    have := congrFun hbc ∅
    rw [hb0, map_zero] at this
    simpa [c] using this.symm
  rw [← zero_mk 1, mk_eq] at h0
  obtain ⟨u, hu⟩ := h0
  have hu' : (u : R) • n = 0 := by simpa [Submonoid.smul_def] using hu
  exact (IsUnit.smul_eq_zero (submonoid_empty_le_isUnit x u.2)).mp hu'

section Quotient

variable (x N)

/-- Componentwise map of Čech cochains induced by an `R`-linear map. -/
noncomputable def locMap {N' : Type*} [AddCommGroup N'] [Module R N'] (g : N →ₗ[R] N')
    (S : Finset ι) :
    LocalizedModule (submonoid x S) N →ₗ[R] LocalizedModule (submonoid x S) N' :=
  IsLocalizedModule.map (submonoid x S) (mkLinearMap (submonoid x S) N)
    (mkLinearMap (submonoid x S) N') g

variable {x N}

omit [LinearOrder ι] in
/-- `locMap g` sends `n / s` to `g n / s`. -/
theorem locMap_mk {N' : Type*} [AddCommGroup N'] [Module R N'] (g : N →ₗ[R] N')
    {S : Finset ι} (n : N) (s : submonoid x S) : locMap x N g S (mk n s) = mk (g n) s := by
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk_eq_mk', locMap,
    IsLocalizedModule.map_mk']

omit [LinearOrder ι] in
/-- `locMap g` commutes with the localization maps. -/
theorem locMap_restrict {N' : Type*} [AddCommGroup N'] [Module R N'] (g : N →ₗ[R] N')
    {S T : Finset ι} (h : S ⊆ T) (y : LocalizedModule (submonoid x S) N) :
    locMap x N g T (restrict x N h y) = restrict x N' h (locMap x N g S y) := by
  induction y using LocalizedModule.induction_on with
  | h n s => simp [restrict_mk, locMap_mk]

/-- `locMap g`, applied componentwise, commutes with the Čech differential. -/
theorem locMap_d {N' : Type*} [AddCommGroup N'] [Module R N'] (g : N →ₗ[R] N')
    (c : Cochain x N) (T : Finset ι) :
    locMap x N g T (d x N c T) = d x N' (fun S => locMap x N g S (c S)) T := by
  simp [d_apply, locMap_restrict]

variable {r : R}

omit [LinearOrder ι] in
/-- `r` acts as zero on every localization of `N / r N`. -/
theorem smul_mk_quotSMulTop_eq_zero {S : Finset ι}
    (y : LocalizedModule (submonoid x S) (QuotSMulTop r N)) : r • y = 0 := by
  induction y using LocalizedModule.induction_on with
  | h q s =>
    rw [smul'_mk]
    induction q using Submodule.Quotient.induction_on with
    | H n =>
      rw [← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.smul_mem_pointwise_smul n r ⊤ trivial), zero_mk]

omit [LinearOrder ι] in
/-- If `r` is a nonzerodivisor on `N`, it is a nonzerodivisor on every localization of `N`. -/
theorem smul_injective_localizedModule (hr : IsSMulRegular N r) (S : Finset ι) :
    Function.Injective fun y : LocalizedModule (submonoid x S) N => r • y := by
  intro y y' hyy'
  simp only at hyy'
  rw [← sub_eq_zero, ← smul_sub] at hyy'
  rw [← sub_eq_zero]
  generalize y - y' = z at hyy'
  induction z using LocalizedModule.induction_on with
  | h n s =>
    rw [smul'_mk, ← zero_mk s, mk_eq] at hyy'
    obtain ⟨u, hu⟩ := hyy'
    simp only [smul_zero] at hu
    rw [← zero_mk s, mk_eq]
    refine ⟨u, ?_⟩
    simp only [smul_zero, Submonoid.smul_def] at hu ⊢
    apply hr
    simp only [smul_zero]
    rw [smul_comm r (u : R), smul_comm r (s : R)]
    exact hu

omit [LinearOrder ι] in
/-- An element of `N_{x_S}` that maps to zero in `(N / r N)_{x_S}` is divisible by `r`. -/
theorem exists_smul_eq_of_locMap_mkQ_eq_zero {S : Finset ι}
    {y : LocalizedModule (submonoid x S) N}
    (hy : locMap x N (r • (⊤ : Submodule R N)).mkQ S y = 0) :
    ∃ w, r • w = y := by
  induction y using LocalizedModule.induction_on with
  | h n s =>
    rw [locMap_mk, ← zero_mk (1 : submonoid x S), mk_eq] at hy
    obtain ⟨u, hu⟩ := hy
    simp only [smul_zero, one_smul, Submonoid.smul_def] at hu
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hu
    obtain ⟨m, -, hm⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hu
    rw [← Submonoid.smul_def] at hm
    refine ⟨mk m (u * s), ?_⟩
    rw [smul'_mk, hm, mk_cancel_common_left]

end Quotient

/-- **Čech cohomology modulo a regular element.** If `r` is a nonzerodivisor on `N` and the
Čech cohomology of `N` on `x` vanishes in degrees `i` and `i + 1`, then the Čech cohomology of
`N / r N` vanishes in degree `i`. -/
theorem IsCechAcyclicAt.quotSMulTop {r : R} (hr : IsSMulRegular N r) {i : ℕ}
    (h₀ : IsCechAcyclicAt x N i) (h₁ : IsCechAcyclicAt x N (i + 1)) :
    IsCechAcyclicAt x (QuotSMulTop r N) i := by
  classical
  intro z hz hdz
  let π := (r • (⊤ : Submodule R N)).mkQ
  have hsurj : ∀ S, Function.Surjective (locMap x N π S) := fun S =>
    IsLocalizedModule.map_surjective _ _ _ _ (Submodule.mkQ_surjective _)
  -- lift `z` to a cochain of `N` concentrated in degree `i`
  let y : Cochain x N := fun S => if S.card = i then (hsurj S (z S)).choose else 0
  have hy : ∀ S, locMap x N π S (y S) = z S := fun S => by
    by_cases hS : S.card = i
    · simp only [y, ite_eq_left hS]
      exact (hsurj S (z S)).choose_spec
    · simp only [y, ite_eq_right hS, map_zero, hz S hS]
  have hyc : ∀ S, S.card ≠ i → y S = 0 := fun S hS => by simp [y, hS]
  -- its differential is divisible by `r`
  have hdy : ∀ T, ∃ w, r • w = d x N y T := fun T =>
    exists_smul_eq_of_locMap_mkQ_eq_zero (by
      rw [locMap_d, show (fun S => locMap x N π S (y S)) = z from funext hy]
      exact congrFun hdz T)
  let w : Cochain x N := fun T => if T.card = i + 1 then (hdy T).choose else 0
  have hw : r • w = d x N y := by
    funext T
    by_cases hT : T.card = i + 1
    · simp only [Pi.smul_apply, w, ite_eq_left hT]
      exact (hdy T).choose_spec
    · simp only [Pi.smul_apply, w, ite_eq_right hT, smul_zero]
      exact (d_apply_eq_zero_of_card x N hyc hT).symm
  have hwc : ∀ S, S.card ≠ i + 1 → w S = 0 := fun S hS => by simp [w, hS]
  have hdw : d x N w = 0 := by
    funext T
    apply smul_injective_localizedModule hr T
    simp only [Pi.zero_apply, smul_zero]
    rw [← Pi.smul_apply r (d x N w) T, ← map_smul, hw, d_d]
    rfl
  obtain ⟨u, hu, hdu⟩ := h₁ w hwc hdw
  have huc : ∀ S, S.card ≠ i → u S = 0 := fun S hS => hu S (by omega)
  have hcyc : d x N (y - r • u) = 0 := by
    rw [map_sub, map_smul, hdu, hw, sub_self]
  obtain ⟨b, hb, hdb⟩ := h₀ (y - r • u)
    (fun S hS => by simp [hyc S hS, huc S hS]) hcyc
  refine ⟨fun S => locMap x N π S (b S), fun S hS => by simp [hb S hS], ?_⟩
  funext T
  rw [← locMap_d, hdb, Pi.sub_apply, map_sub, hy, Pi.smul_apply, map_smul,
    smul_mk_quotSMulTop_eq_zero, sub_zero]

end Complex

end MathlibExt.RingTheory.CechComplex
