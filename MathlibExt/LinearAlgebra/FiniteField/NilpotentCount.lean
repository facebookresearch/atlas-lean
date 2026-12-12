/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.LinearAlgebra.FiniteDimensional.FittingDecomposition

/-!
# The number of nilpotent endomorphisms over a finite field

Let `N n` count nilpotent maps and `G n` count automorphisms in dimension `n`. Fitting's
decomposition splits any endomorphism into its nilpotent and invertible parts. Counting both
parts, and counting the ways to choose bases of their complementary spaces, gives the identity
$q^{n^2}/G_n = \sum_{k=0}^n N_k/G_k$. Subtracting the identity in consecutive dimensions
yields the Fine–Herstein formula without enumerating similarity classes.
-/

open Module LinearMap
namespace FiniteNilpotentCount
private abbrev Space (K : Type*) (n : ℕ) := Fin n → K
private abbrev Nil (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {T : End K V // IsNilpotent T}
private abbrev Spl (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {s : Submodule K V × Submodule K V // IsCompl s.1 s.2}
private abbrev Part {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (s : Spl K V) :=
  Nil K s.1.1 × (s.1.2 ≃ₗ[K] s.1.2)
private noncomputable def assemble {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Spl K V) (b : Part s) : End K V :=
  (s.1.1.prodEquivOfIsCompl s.1.2 s.2).conj (b.1.val.prodMap b.2.toLinearMap)
private noncomputable abbrev splitCount (K : Type*) [Field K] (n k : ℕ) :=
  Nat.card {s : Spl K (Space K n) // finrank K s.val.1 = k}
private noncomputable abbrev N (K : Type*) [Field K] (n : ℕ) := Nat.card (Nil K (Space K n))
private noncomputable abbrev G (K : Type*) [Field K] (n : ℕ) := Nat.card (Space K n ≃ₗ[K] Space K n)
end FiniteNilpotentCount

namespace FiniteNilpotentCount

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma assemble_pow_apply_prodEquiv (s : Spl K V) (b : Part s) (k : ℕ)
    (u : s.1.1) (w : s.1.2) :
    (assemble s b ^ k) ((s.1.1.prodEquivOfIsCompl s.1.2 s.2) (u, w)) =
      (s.1.1.prodEquivOfIsCompl s.1.2 s.2) ((b.1.val ^ k) u, (b.2 ^ k) w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, assemble, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply, pow_succ', pow_succ']
    rfl

/-- A power killing the nilpotent block recovers both summands from the assembled map. -/
private lemma assemble_ker_range_pow (s : Spl K V) (b : Part s) {k : ℕ} (hk : b.1.val ^ k = 0) :
    LinearMap.ker (assemble s b ^ k) = s.1.1 ∧ LinearMap.range (assemble s b ^ k) = s.1.2 := by
  let e := s.1.1.prodEquivOfIsCompl s.1.2 s.2
  have hpow (u : s.1.1) (w : s.1.2) :
      (assemble s b ^ k) (e (u, w)) = ((b.2 ^ k) w : s.1.2) := by
    rw [assemble_pow_apply_prodEquiv, hk]
    simp
  constructor
  · ext x
    obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective x
    rw [LinearMap.mem_ker, hpow, ← Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero _ _ s.2]
    change (((b.2 ^ k) w : s.1.2) : V) = 0 ↔ (e.symm (e (u, w))).2 = 0
    simp
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective x
      rw [hpow]
      exact Subtype.prop _
    · intro x hx
      let w : s.1.2 := ⟨x, hx⟩
      refine ⟨e (0, (b.2 ^ k).symm w), ?_⟩
      rw [hpow, LinearEquiv.apply_symm_apply]

/-- An endomorphism determines its ordered nilpotent/invertible decomposition. -/
private theorem assemble_injective :
    Function.Injective (fun d : Σ s : Spl K V, Part s => assemble d.1 d.2) := by
  rintro ⟨s, b⟩ ⟨t, c⟩ h
  change assemble s b = assemble t c at h
  obtain ⟨m, hm⟩ := b.1.prop
  obtain ⟨n, hn⟩ := c.1.prop
  obtain ⟨hs₁, hs₂⟩ := assemble_ker_range_pow s b (k := m + n) (by simp [pow_add, hm])
  obtain ⟨ht₁, ht₂⟩ := assemble_ker_range_pow t c (k := m + n) (by simp [pow_add, hn])
  rw [h] at hs₁ hs₂
  have hst : s = t := Subtype.ext (Prod.ext (hs₁.symm.trans ht₁) (hs₂.symm.trans ht₂))
  subst t
  have hblocks := (s.1.1.prodEquivOfIsCompl s.1.2 s.2).conj.injective h
  suffices hbc : b = c by rw [hbc]
  apply Prod.ext
  · apply Subtype.ext
    apply LinearMap.ext
    intro u
    exact congrArg Prod.fst (LinearMap.congr_fun hblocks (u, 0))
  · apply LinearEquiv.ext
    intro w
    exact congrArg Prod.snd (LinearMap.congr_fun hblocks (0, w))

end FiniteNilpotentCount

namespace FiniteNilpotentCount

/-- Every endomorphism is assembled from its nilpotent and invertible Fitting summands. -/
private theorem assemble_surjective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    Function.Surjective (fun d : Σ s : Spl K V, Part s => assemble d.1 d.2) := by
  intro T
  let n := finrank K V
  let P := ker (T ^ n)
  let Q := range (T ^ n)
  have hPQ : IsCompl P Q := T.isCompl_ker_pow_finrank_range_pow_finrank
  have hcomm (x : V) : (T ^ n) (T x) = T ((T ^ n) x) :=
    DFunLike.congr_fun ((Commute.refl T).pow_left n).eq x
  have hP (x : V) (hx : x ∈ P) : T x ∈ P := by
    change (T ^ n) x = 0 at hx
    change (T ^ n) (T x) = 0
    rw [hcomm, hx, map_zero]
  have hQ (x : V) (hx : x ∈ Q) : T x ∈ Q := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨T y, hcomm y⟩
  have hnil : IsNilpotent (T.restrict hP) := by
    refine ⟨n, ?_⟩
    rw [Module.End.pow_restrict]
    exact LinearMap.ext fun x => Subtype.ext x.property
  have hinj : Function.Injective (T.restrict hQ) := by
    apply ker_eq_bot.mp (ker_eq_bot'.mpr ?_)
    intro x hx
    have hker : ker T ≤ P := by simpa only [pow_one] using T.ker_pow_le_ker_pow_finrank 1
    have hxP : (x : V) ∈ P := hker (congrArg Subtype.val hx)
    exact Subtype.ext (Submodule.disjoint_def.mp hPQ.disjoint x hxP x.property)
  let e := P.prodEquivOfIsCompl Q hPQ
  let b := LinearEquiv.ofInjectiveEndo (T.restrict hQ) hinj
  refine ⟨⟨⟨(P, Q), hPQ⟩, ⟨⟨T.restrict hP, hnil⟩, b⟩⟩, ?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := e.surjective v
  change e (((T.restrict hP).prodMap b.toLinearMap) (e.symm (e x))) = T (e x)
  rw [e.symm_apply_apply]
  exact (T.map_add (x.1 : V) (x.2 : V)).symm

end FiniteNilpotentCount

namespace FiniteNilpotentCount

/-- Counting frames of ordered complementary subspaces gives the full linear group. -/
private theorem splitCount_mul_G_mul_G (K : Type*) [Field K] (n k : ℕ) (hk : k ≤ n) :
    splitCount K n k * G K k * G K (n - k) = G K n := by
  classical
  let A := Space K k
  let B := Space K (n - k)
  let V := Space K n
  let S := {s : Spl K V // finrank K s.val.1 = k}
  have dimStd (m : ℕ) : finrank K (Space K m) = m := by simp [Space]
  -- One choice of frame identifies all the frames on each summand with its standard GL.
  let L (s : S) : A ≃ₗ[K] s.1.1.1 := LinearEquiv.ofFinrankEq _ _ ((dimStd k).trans s.2.symm)
  let R (s : S) : B ≃ₗ[K] s.1.1.2 := LinearEquiv.ofFinrankEq _ _ (by
    have h := Submodule.finrank_add_eq_of_isCompl s.1.2
    rw [s.2, dimStd n] at h
    rw [dimStd (n - k)]
    omega)
  let D := S × (A ≃ₗ[K] A) × (B ≃ₗ[K] B)
  let frame (p : D) : (A × B) ≃ₗ[K] V :=
    ((p.2.1.trans (L p.1)).prodCongr (p.2.2.trans (R p.1))).trans
      (p.1.1.1.1.prodEquivOfIsCompl p.1.1.1.2 p.1.1.2)
  let left (e : (A × B) ≃ₗ[K] V) := e.toLinearMap.comp (inl K A B)
  let right (e : (A × B) ≃ₗ[K] V) := e.toLinearMap.comp (inr K A B)
  -- Restriction to each coordinate axis recovers precisely the indicated subspace.
  have leftRange (p : D) : (left (frame p)).range = p.1.1.1.1 := by
    have h : left (frame p) = p.1.1.1.1.subtype.comp (p.2.1.trans (L p.1)).toLinearMap := by
      apply LinearMap.ext
      intro x
      simp [left, frame]
    rw [h, range_comp_of_range_eq_top _ (p.2.1.trans (L p.1)).range, Submodule.range_subtype]
  have rightRange (p : D) : (right (frame p)).range = p.1.1.1.2 := by
    have h : right (frame p) = p.1.1.1.2.subtype.comp (p.2.2.trans (R p.1)).toLinearMap := by
      apply LinearMap.ext
      intro x
      simp [right, frame]
    rw [h, range_comp_of_range_eq_top _ (p.2.2.trans (R p.1)).range, Submodule.range_subtype]
  have inj : Function.Injective frame := by
    rintro ⟨s, a, b⟩ ⟨t, c, d⟩ h
    have hs : s = t := by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact (leftRange (s, a, b)).symm.trans ((congrArg (fun e => (left e).range) h).trans
          (leftRange (t, c, d)))
      · exact (rightRange (s, a, b)).symm.trans ((congrArg (fun e => (right e).range) h).trans
          (rightRange (t, c, d)))
    subst t
    refine Prod.ext ?_ ?_
    · rfl
    apply Prod.ext
    · apply LinearEquiv.ext
      intro x
      apply (L s).injective
      apply Subtype.ext
      simpa [frame] using DFunLike.congr_fun h (x, 0)
    · apply LinearEquiv.ext
      intro y
      apply (R s).injective
      apply Subtype.ext
      simpa [frame] using DFunLike.congr_fun h (0, y)
  have surj : Function.Surjective frame := by
    intro e
    let l := LinearEquiv.ofInjective (left e) (e.injective.comp inl_injective)
    let r := LinearEquiv.ofInjective (right e) (e.injective.comp inr_injective)
    have hc : IsCompl (left e).range (right e).range := by
      simpa only [left, right, range_comp] using Submodule.isCompl_map e isCompl_range_inl_inr
    let s : S := ⟨⟨((left e).range, (right e).range), hc⟩, l.finrank_eq.symm.trans (dimStd k)⟩
    refine ⟨(s, l.trans (L s).symm, r.trans (R s).symm), ?_⟩
    apply LinearEquiv.ext
    rintro ⟨x, y⟩
    change ((L s ((L s).symm (l x)) : s.1.1.1) : V) + ((R s ((R s).symm (r y)) : s.1.1.2) : V) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    change e (x, 0) + e (0, y) = e (x, y)
    rw [← map_add]
    simp
  -- A fixed identification of the product with V turns the full frame torsor into GL(V).
  let i : V ≃ₗ[K] A × B := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_prod, dimStd n, dimStd k, dimStd (n - k), Nat.add_sub_of_le hk])
  let torsor : ((A × B) ≃ₗ[K] V) ≃ (V ≃ₗ[K] V) := {
    toFun e := i.trans e
    invFun e := i.symm.trans e
    left_inv e := by apply LinearEquiv.ext; intro x; simp
    right_inv e := by apply LinearEquiv.ext; intro x; simp }
  have count := Nat.card_congr ((Equiv.ofBijective frame ⟨inj, surj⟩).trans torsor)
  simpa only [D, Nat.card_prod, Nat.mul_assoc] using count

end FiniteNilpotentCount

namespace FiniteNilpotentCount

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Conjugation transports nilpotent endomorphisms between isomorphic spaces. -/
private def nilEquivOfLinearEquiv (e : V ≃ₗ[K] W) : Nil K V ≃ Nil K W := by
  let c := LinearEquiv.conjAlgEquiv K e
  refine c.toEquiv.subtypeEquiv ?_
  intro T
  change IsNilpotent T ↔ IsNilpotent (c T)
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [← map_pow, hm, map_zero]⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, c.injective (by rwa [map_pow, map_zero])⟩

private lemma nil_card_congr (e : V ≃ₗ[K] W) : Nat.card (Nil K V) = Nat.card (Nil K W) :=
  Nat.card_congr (nilEquivOfLinearEquiv e)

private def autEquivOfLinearEquiv (e : V ≃ₗ[K] W) : (V ≃ₗ[K] V) ≃ (W ≃ₗ[K] W) where
  toFun a := (e.symm.trans a).trans e
  invFun b := (e.trans b).trans e.symm
  left_inv a := by ext; simp
  right_inv b := by ext; simp

/-- A fixed splitting has one nilpotent decoration on the first summand and one
invertible decoration on the complementary summand. -/
private lemma card_part {n k : ℕ} (s : Spl K (Space K n)) (hk : finrank K s.val.1 = k) :
    Nat.card (Part s) = N K k * G K (n - k) := by
  have h := (s.val.1.prodEquivOfIsCompl s.val.2 s.property).finrank_eq
  rw [finrank_prod, hk, finrank_fin_fun] at h
  let eU : s.val.1 ≃ₗ[K] Space K k := LinearEquiv.ofFinrankEq _ _ (by rwa [finrank_fin_fun])
  let eW : s.val.2 ≃ₗ[K] Space K (n - k) := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_fin_fun]; omega)
  exact (Nat.card_prod _ _).trans (congrArg₂ (· * ·) (nil_card_congr eU)
    (Nat.card_congr (autEquivOfLinearEquiv eW)))

/-- Count all decorated splittings by the dimension of the first summand. -/
private theorem card_decorated_splittings (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Nat.card (Σ s : Spl K (Space K n), Part s) =
      ∑ k ∈ Finset.range (n + 1), splitCount K n k * N K k * G K (n - k) := by
  classical
  have : Finite (Submodule K (Space K n)) := Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Spl K (Space K n))
  have (s : Spl K (Space K n)) : Finite (Part s) := by
    have : Finite (End K s.val.1) := Finite.of_injective _ DFunLike.coe_injective
    have : Finite (s.val.2 ≃ₗ[K] s.val.2) := Finite.of_injective _ DFunLike.coe_injective
    infer_instance
  let d (s : Spl K (Space K n)) := finrank K s.val.1
  have hd (s : Spl K (Space K n)) : d s ∈ Finset.range (n + 1) := by
    have h := s.val.1.finrank_le
    rw [finrank_fin_fun] at h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  rw [Nat.card_sigma, ← Finset.sum_fiberwise_of_maps_to (g := d) (fun s _ => hd s)]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = ∑ _s ∈ Finset.univ.filter (fun s => d s = k), N K k * G K (n - k) :=
      Finset.sum_congr rfl fun s hs => card_part s (Finset.mem_filter.mp hs).2
    _ = splitCount K n k * (N K k * G K (n - k)) := by
      rw [Finset.sum_const, nsmul_eq_mul, splitCount, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      rfl
    _ = _ := (Nat.mul_assoc _ _ _).symm

end FiniteNilpotentCount

namespace FiniteNilpotentCount

variable (K : Type*) [Field K] [Finite K]

private theorem G_eq_prod (n : ℕ) :
    G K n = ∏ i : Fin n, ((Nat.card K) ^ n - (Nat.card K) ^ (i : ℕ)) := by
  let _ := Fintype.ofFinite K
  let e := (Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := K)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Space K n))
  calc
    G K n = Nat.card (Matrix.GeneralLinearGroup (Fin n) K) := Nat.card_congr e.symm.toEquiv
    _ = _ := by simpa only [Nat.card_eq_fintype_card] using (Matrix.card_GL_field (𝔽 := K) n)

private theorem G_succ (n : ℕ) :
    G K (n + 1) = (((Nat.card K) ^ (n + 1) - 1) * (Nat.card K) ^ n) * G K n := by
  let q := Nat.card K
  rw [G_eq_prod, G_eq_prod, Fin.prod_univ_succ]
  change (q ^ (n + 1) - q ^ 0) * (∏ i : Fin n, (q ^ (n + 1) - q ^ ((i : ℕ) + 1))) = _
  have h (i : Fin n) : q ^ (n + 1) - q ^ ((i : ℕ) + 1) = q * (q ^ n - q ^ (i : ℕ)) := by
    rw [Nat.mul_sub, ← pow_succ', ← pow_succ']
  simp only [pow_zero, h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_assoc, q]

private theorem G_pos (n : ℕ) : 0 < G K n := by
  have : Finite (Space K n ≃ₗ[K] Space K n) := Finite.of_injective
    (fun e : Space K n ≃ₗ[K] Space K n ↦ (e : Space K n → Space K n))
    (fun _ _ h ↦ LinearEquiv.ext (congrFun h))
  exact Nat.card_pos

end FiniteNilpotentCount

namespace FiniteNilpotentCount

/-- Recover each numerator from the normalized partial sums and the denominator recurrence. -/
private theorem count_eq_pow_of_normalized_sum (q : ℕ) (N G : ℕ → ℕ)
    (hq : 2 ≤ q) (hG : ∀ n, 0 < G n)
    (hrec : ∀ n, G (n + 1) = (q ^ (n + 1) - 1) * q ^ n * G n)
    (hsum : ∀ n : ℕ, (q : ℚ) ^ (n * n) / (G n : ℚ) =
      ∑ k ∈ Finset.range (n + 1), (N k : ℚ) / (G k : ℚ))
    (n : ℕ) : N n = q ^ (n * (n - 1)) := by
  have hne (k : ℕ) : (G k : ℚ) ≠ 0 := by exact_mod_cast (hG k).ne'
  cases n with
  | zero =>
    have h : (1 : ℚ) / G 0 = (N 0 : ℚ) / G 0 := by simpa using hsum 0
    field_simp [hne] at h
    simpa using (show N 0 = 1 by exact_mod_cast h.symm)
  | succ n =>
    have h := hsum (n + 1)
    rw [Finset.sum_range_succ, ← hsum n] at h
    have hdiff : (N (n + 1) : ℚ) / G (n + 1) =
        (q : ℚ) ^ ((n + 1) * (n + 1)) / G (n + 1) - (q : ℚ) ^ (n * n) / G n := by
      linarith only [h]
    have hone : 1 ≤ q ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    have hrecQ := congrArg (Nat.cast : ℕ → ℚ) (hrec n)
    push_cast [Nat.cast_sub hone] at hrecQ
    have hprod : ((q : ℚ) ^ (n * n) / G n) * G (n + 1) =
        (q : ℚ) ^ (n * n) * (((q : ℚ) ^ (n + 1) - 1) * (q : ℚ) ^ n) := by
      rw [hrecQ]
      field_simp [hne]
    have hnext := (div_eq_iff (hne (n + 1))).mp hdiff
    rw [sub_mul, div_mul_cancel₀ _ (hne (n + 1)), hprod] at hnext
    have hexp : (n + 1) * (n + 1) = (n * n + n) + (n + 1) := by ring
    have hpow : (N (n + 1) : ℚ) = (q : ℚ) ^ ((n + 1) * n) := by
      rw [hnext, hexp, show (n + 1) * n = n * n + n by ring,
        pow_add _ (n * n + n) (n + 1), pow_add _ (n * n) n]
      ring
    simp only [Nat.succ_sub_one]
    exact_mod_cast hpow

end FiniteNilpotentCount

namespace FiniteNilpotentCount
variable {K : Type*} [Field K]

/-- Divide the count of decorated splittings by the number of bases: the automorphism
factor for the invertible summand cancels, leaving one term per possible nilpotent dimension. -/
private theorem normalize (n : ℕ)
    (hend : Nat.card K ^ (n * n) = ∑ k ∈ Finset.range (n + 1),
      splitCount K n k * N K k * G K (n - k))
    (hframes : ∀ k ≤ n, splitCount K n k * G K k * G K (n - k) = G K n)
    (hpos : ∀ k : ℕ, 0 < G K k) :
    (Nat.card K : ℚ) ^ (n * n) / (G K n : ℚ) =
      ∑ k ∈ Finset.range (n + 1), (N K k : ℚ) / (G K k : ℚ) := by
  have hc : ((Nat.card K : ℚ) ^ (n * n)) = ∑ k ∈ Finset.range (n + 1),
      (splitCount K n k : ℚ) * N K k * G K (n - k) := by exact_mod_cast hend
  rw [hc, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have h := hframes k (by simpa using hk)
  have hg : (splitCount K n k : ℚ) * G K k * G K (n - k) = G K n := by exact_mod_cast h
  have hnk : (G K n : ℚ) ≠ 0 := by exact_mod_cast (hpos n).ne'
  have hkk : (G K k : ℚ) ≠ 0 := by exact_mod_cast (hpos k).ne'
  rw [← div_eq_mul_inv]
  apply (div_eq_div_iff hnk hkk).mpr
  rw [← hg]; ring

private lemma card_endo_coord (n : ℕ) : Nat.card (End K (Space K n)) = Nat.card K ^ (n * n) := by
  classical
  rw [Nat.card_congr (LinearMap.toMatrixAlgEquiv' (R := K) (n := Fin n)).toEquiv,
    Matrix.card_matrix]; simp

end FiniteNilpotentCount

namespace FiniteNilpotentCount
variable (K : Type*) [Field K] [Finite K]

private theorem coordinate_count (n : ℕ) : N K n = Nat.card K ^ (n * (n - 1)) := by
  let _ := Fintype.ofFinite K
  have hq : 2 ≤ Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  apply count_eq_pow_of_normalized_sum (Nat.card K) (N K) (G K) hq (G_pos K) (G_succ K)
  intro m
  let e := Equiv.ofBijective (fun d : Σ s : Spl K (Space K m), Part s => assemble d.1 d.2)
    ⟨assemble_injective, assemble_surjective⟩
  apply normalize m _ (fun k hk => splitCount_mul_G_mul_G K m k hk) (G_pos K)
  exact (card_endo_coord (K := K) m).symm.trans
    ((Nat.card_congr e).symm.trans (card_decorated_splittings K m))

end FiniteNilpotentCount

namespace Module.End
open FiniteNilpotentCount

/-- **Counting nilpotent endomorphisms over a finite field.** If $K$ has $q$ elements and $V$
has dimension $n$ over $K$, exactly $q^{n(n-1)}$ endomorphisms of $V$ are nilpotent. This is
a count of individual maps, not of Jordan types or similarity classes. At $n=0$ the unique map
is zero and the count is one.

Source: T. Leinster, *The Probability That an Operator Is Nilpotent*, Amer. Math. Monthly 128
(2021), no. 4, 371–375, [DOI](https://doi.org/10.1080/00029890.2021.1868384), read in
[arXiv:1912.12562v2, §1, p. 1](https://arxiv.org/pdf/1912.12562v2#page=1) and
[§3, Theorem 5, p. 4](https://arxiv.org/pdf/1912.12562v2#page=4). Leinster credits the first
published proof to Fine and Herstein (1958), whose paper was not read. The proof here counts
Fitting decompositions and compares successive dimensions rather than using marked vectors. -/
public theorem natCard_isNilpotent (K V : Type*) [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] : Nat.card {T : End K V // IsNilpotent T} =
      Nat.card K ^ (finrank K V * (finrank K V - 1)) := by
  let n := finrank K V
  let e := (Module.finBasis K V).equivFun
  exact (nil_card_congr e).trans (coordinate_count K n)

end Module.End

namespace Matrix

/-- **Counting nilpotent square matrices over a finite field.** Among the $q^{n^2}$ matrices
of size $n$ over a field with $q$ elements, exactly $q^{n(n-1)}$ have a power equal to zero.
The formula includes the empty matrix.

Source: T. Leinster, *The Probability That an Operator Is Nilpotent*, Amer. Math. Monthly 128
(2021), no. 4, 371–375, [DOI](https://doi.org/10.1080/00029890.2021.1868384), read in
[arXiv:1912.12562v2, §1, p. 1](https://arxiv.org/pdf/1912.12562v2#page=1). Leinster attributes
the first published proof to Fine and Herstein (1958); their paper was not read. -/
public theorem natCard_isNilpotent (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // IsNilpotent A} = Nat.card K ^ (n * (n - 1)) := by
  let e := Matrix.toLinAlgEquiv' (R := K) (n := Fin n)
  let f := e.toEquiv.subtypeEquiv (p := IsNilpotent) (q := IsNilpotent)
    (fun x => (IsNilpotent.map_iff (f := e) e.injective).symm)
  exact (Nat.card_congr f).trans (by
    simpa using Module.End.natCard_isNilpotent K (Fin n → K))

end Matrix
