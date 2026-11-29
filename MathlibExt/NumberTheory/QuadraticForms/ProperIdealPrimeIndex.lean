/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.ProperIdealConj
public import MathlibExt.NumberTheory.QuadraticForms.ProperIdealRootLattice
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# The index of `𝔭𝔟` in `𝔟` for an ideal of prime norm

Let `𝒪 = ℤ + ℤω` be an order in an imaginary quadratic field, `𝔭 ⊆ 𝒪` a proper ideal of `𝒪` of
prime index `p`, and `𝔟` a proper ideal of `𝒪`, all lattices in `ℂ`. Then `𝔭𝔟 ⊆ 𝔟` has index `p`
(`PeriodPair.lattice_mul_le_and_relIndex_eq_of_relIndex_eq_prime`).

The proof squeezes `𝔭𝔟` between `p𝔟` and `𝔟`, with `[𝔟 : p𝔟] = p²`, and rules out the indices `1`
and `p²` by cancelling `𝔟`: a nonzero multiple of `𝔟` is a proper ideal contained in `𝒪`, which is
invertible by `PeriodPair.lattice_mul_map_conj_eq_relIndex_smul_of_isProperIdeal`.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 17,
  Theorem 17.10 and the proof of Theorem 17.14, p. 8 (cited as stated).
-/

@[expose] public section

open scoped Pointwise

namespace PeriodPair

/-- `p L` has index `p²` in a period lattice `L`. -/
private theorem relIndex_smul_lattice (L : PeriodPair) (p : ℕ) [hp : Fact p.Prime] :
    ((p : ℤ) • L.lattice).toAddSubgroup.relIndex L.lattice.toAddSubgroup = p ^ 2 := by
  set e := L.latticeEquivProd
  let φ : L.lattice.toAddSubgroup →+ ZMod p × ZMod p :=
    AddMonoidHom.mk' (fun x => ((((e x).1 : ℤ) : ZMod p), (((e x).2 : ℤ) : ZMod p))) (fun x y => by
      simp only [map_add, Prod.fst_add, Prod.snd_add, Int.cast_add, Prod.mk_add_mk])
  have hker : ((p : ℤ) • L.lattice).toAddSubgroup.addSubgroupOf L.lattice.toAddSubgroup =
      φ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup,
      Submodule.mem_smul_pointwise_iff_exists, AddMonoidHom.mem_ker]
    simp only [φ, AddMonoidHom.mk'_apply, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hx : x = (p : ℤ) • (⟨y, hy⟩ : L.lattice) := Subtype.ext hxy.symm
      have : e x = (p : ℤ) • e ⟨y, hy⟩ := by rw [hx, map_zsmul]
      rw [this]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨(e.symm (a, b) : ℂ), (e.symm (a, b)).2, ?_⟩
      have : (p : ℤ) • e.symm (a, b) = (x : L.lattice) := by
        apply e.injective
        rw [map_zsmul, LinearEquiv.apply_symm_apply]
        ext
        · simp [ha]
        · simp [hb]
      rw [← this]
      rfl
  rw [AddSubgroup.relIndex, hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr,
    AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod, sq]
  intro ⟨a, b⟩
  refine ⟨⟨e.symm (a.val, b.val), (e.symm (a.val, b.val)).2⟩, ?_⟩
  simp [φ]

/-- For a proper ideal `L` of `𝒪 = ℤ + ℤω`, `L 𝒪 = L`. -/
private theorem lattice_mul_eq_self {𝒪 : Subring ℂ} {ω : ℂ} (hω : ω.im ≠ 0)
    (h𝒪 : (𝒪 : Set ℂ) = (ofTau ω hω).lattice) {L : PeriodPair} (hL : L.IsProperIdeal 𝒪) :
    L.lattice * (ofTau ω hω).lattice = L.lattice := by
  refine le_antisymm (Submodule.mul_le.mpr fun x hx y hy => ?_) fun x hx => ?_
  · have hy' : y ∈ L.endomorphismRing := by
      rw [hL]; exact (h𝒪.symm ▸ hy : y ∈ (𝒪 : Set ℂ))
    rw [mul_comm]
    exact hy' x hx
  · have h1 : (1 : ℂ) ∈ (ofTau ω hω).lattice := by
      rw [← SetLike.mem_coe, ← h𝒪]; exact 𝒪.one_mem
    simpa using Submodule.mul_mem_mul hx h1

/-- An integer multiple `(N : ℤ) • S` is the complex multiple `(N : ℂ) • S`. -/
private theorem intSMul_eq (N : ℤ) (S : Submodule ℤ ℂ) : N • S = (N : ℂ) • S := by
  ext x
  simp only [Submodule.mem_smul_pointwise_iff_exists, zsmul_eq_mul, smul_eq_mul]

/-- A proper fractional ideal of `𝒪 = ℤ + ℤω` is a nonzero multiple of a proper ideal of `𝒪`
contained in `𝒪`. -/
private theorem exists_smul_eq_of_isProperIdeal {𝒪 : Subring ℂ} {ω : ℂ} (hω : ω.im ≠ 0)
    (h𝒪 : (𝒪 : Set ℂ) = (ofTau ω hω).lattice) {B : PeriodPair} (hB : B.IsProperIdeal 𝒪) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ L : PeriodPair, L.IsProperIdeal 𝒪 ∧ (L.lattice : Set ℂ) ⊆ 𝒪 ∧
      B.lattice = d • L.lattice := by
  obtain ⟨τ, c, hc, hBc⟩ := exists_isHomothetic_ofTau B
  set T := ofTau τ τ.im_pos.ne'
  have hT : T.IsProperIdeal 𝒪 :=
    (IsHomothetic.endomorphismRing_eq ⟨c, hc, hBc⟩).symm.trans hB
  have hω𝒪 : ω ∈ 𝒪 := by
    rw [← SetLike.mem_coe, h𝒪, SetLike.mem_coe, mem_lattice]
    exact ⟨0, 1, by simp [ofTau]⟩
  have hωT : ω * 1 ∈ T.lattice := by
    have : ω ∈ T.endomorphismRing := hT ▸ hω𝒪
    exact this 1 (by rw [mem_lattice]; exact ⟨1, 0, by simp [T, ofTau]⟩)
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp hωT
  simp only [T, ofTau, mul_one] at hmn
  have hn : (n : ℂ) ≠ 0 := by
    rintro hn
    rw [hn, zero_mul, add_zero] at hmn
    apply hω
    rw [← hmn]; simp
  set u : ℂˣ := Units.mk0 (n : ℂ) hn
  set L := T.scale u
  have hLT : (L.lattice : Set ℂ) = (u : ℂ) • (T.lattice : Set ℂ) := by
    ext x
    simp only [SetLike.mem_coe, mem_lattice, Set.mem_smul_set, smul_eq_mul, L, scale_ω₁,
      scale_ω₂]
    constructor
    · rintro ⟨a, b, rfl⟩; exact ⟨a * T.ω₁ + b * T.ω₂, ⟨a, b, rfl⟩, by ring⟩
    · rintro ⟨y, ⟨a, b, rfl⟩, rfl⟩; exact ⟨a, b, by ring⟩
  have hL : L.IsProperIdeal 𝒪 :=
    (IsHomothetic.endomorphismRing_eq ⟨u, u.ne_zero, hLT⟩).trans hT
  refine ⟨c * (u : ℂ)⁻¹, mul_ne_zero hc (inv_ne_zero u.ne_zero), L, hL, fun x hx => ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_lattice] at hx
    obtain ⟨a, b, rfl⟩ := hx
    rw [h𝒪, SetLike.mem_coe, mem_lattice]
    refine ⟨a * n - b * m, b, ?_⟩
    simp only [L, scale_ω₁, scale_ω₂, T, ofTau, u, Units.val_mk0]
    rw [← hmn]
    push_cast
    ring
  · ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, ← SetLike.mem_coe, hBc, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hz : (u : ℂ) * y ∈ L.lattice := by
        rw [← SetLike.mem_coe, hLT]; exact ⟨y, hy, rfl⟩
      refine ⟨_, hz, ?_⟩
      rw [smul_eq_mul, smul_eq_mul]
      field_simp [u.ne_zero]
    · rintro ⟨z, hz, rfl⟩
      rw [← SetLike.mem_coe, hLT] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      refine ⟨y, hy, ?_⟩
      simp only [smul_eq_mul]
      field_simp [u.ne_zero]

/-- Multiplication by a nonzero complex number is injective on `ℤ`-submodules of `ℂ`. -/
private theorem smul_cancel {d : ℂ} (hd : d ≠ 0) {S T : Submodule ℤ ℂ} (h : d • S = d • T) :
    S = T := by
  have key : ∀ {S T : Submodule ℤ ℂ}, d • S = d • T → ∀ x, x ∈ S → x ∈ T := by
    intro S T h x hx
    have : d * x ∈ d • T := h ▸ (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp this
    rw [smul_eq_mul, mul_right_inj' hd] at hxy
    exact hxy ▸ hy
  ext x
  exact ⟨key h x, key h.symm x⟩

/-- Cancellation of an invertible proper fractional ideal: if `X B = Y B`, then `X = Y`, for
`X`, `Y` stable under `𝒪 = ℤ + ℤω` and `B` a proper ideal of `𝒪`. -/
private theorem mul_cancel {𝒪 : Subring ℂ} {ω : ℂ} (hω : ω.im ≠ 0)
    (h𝒪 : (𝒪 : Set ℂ) = (ofTau ω hω).lattice) {B : PeriodPair} (hB : B.IsProperIdeal 𝒪)
    {X Y : Submodule ℤ ℂ} (hX : X * (ofTau ω hω).lattice = X)
    (hY : Y * (ofTau ω hω).lattice = Y) (h : X * B.lattice = Y * B.lattice) : X = Y := by
  obtain ⟨d, hd, L, hL, hLle, hBL⟩ := exists_smul_eq_of_isProperIdeal hω h𝒪 hB
  obtain ⟨hN, hN0, -⟩ := lattice_mul_map_conj_eq_relIndex_smul_of_isProperIdeal hω h𝒪 hL hLle
  set N := L.lattice.toAddSubgroup.relIndex (ofTau ω hω).lattice.toAddSubgroup
  set Lbar := L.lattice.map (starRingEnd ℂ).toIntAlgHom.toLinearMap
  rw [hBL, mul_smul_comm, mul_smul_comm] at h
  have h' := smul_cancel hd h
  have h'' : X * (L.lattice * Lbar) = Y * (L.lattice * Lbar) := by
    rw [← mul_assoc, ← mul_assoc, h']
  rw [hN, intSMul_eq, mul_smul_comm, mul_smul_comm, hX, hY] at h''
  exact smul_cancel (by exact_mod_cast hN0) h''

/-- **The index of `𝔭𝔟` in `𝔟` for an ideal `𝔭` of prime norm.** Let `ω ∈ ℂ` be non-real and
`𝒪 ⊆ ℂ` a subring whose underlying set is the lattice `ℤ + ℤω`. Let `𝔭` be the lattice of a
period pair that is a proper ideal of `𝒪`, contained in `𝒪`, of prime index `p = [𝒪 : 𝔭]`, and
let `𝔟` be the lattice of a period pair that is a proper ideal of `𝒪`. Then, for the product
`𝔭𝔟` of `ℤ`-submodules of `ℂ`, `𝔭𝔟 ⊆ 𝔟` and `[𝔟 : 𝔭𝔟] = p`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 17,
proof of Theorem 17.14, p. 8 (`[𝔟 : 𝔞𝔟] = [𝒪 : 𝔞] = N𝔞`), cited as stated. -/
theorem lattice_mul_le_and_relIndex_eq_of_relIndex_eq_prime {𝒪 : Subring ℂ} {ω : ℂ}
    (hω : ω.im ≠ 0) (h𝒪 : (𝒪 : Set ℂ) = (ofTau ω hω).lattice) {P B : PeriodPair}
    (hP : P.IsProperIdeal 𝒪) (hPle : (P.lattice : Set ℂ) ⊆ 𝒪) {p : ℕ} [hp : Fact p.Prime]
    (hPidx : P.lattice.toAddSubgroup.relIndex (ofTau ω hω).lattice.toAddSubgroup = p)
    (hB : B.IsProperIdeal 𝒪) :
    P.lattice * B.lattice ≤ B.lattice ∧
      (P.lattice * B.lattice).toAddSubgroup.relIndex B.lattice.toAddSubgroup = p := by
  set O := (ofTau ω hω).lattice
  have hle : P.lattice * B.lattice ≤ B.lattice := Submodule.mul_le.mpr fun x hx y hy => by
    have hx' : x ∈ B.endomorphismRing := by rw [hB]; exact hPle hx
    exact hx' y hy
  -- `p ∈ 𝔭`, so `p 𝔟 ⊆ 𝔭 𝔟`
  have hpP : (p : ℂ) ∈ P.lattice := by
    have h1 : (1 : ℂ) ∈ O := by rw [← SetLike.mem_coe, ← h𝒪]; exact 𝒪.one_mem
    have hPO : P.lattice ≤ O := fun x hx => by
      rw [← SetLike.mem_coe, ← h𝒪]; exact hPle hx
    have := AddSubgroup.nsmul_index_mem (P.lattice.toAddSubgroup.addSubgroupOf O.toAddSubgroup)
      (⟨1, h1⟩ : O.toAddSubgroup)
    rw [← AddSubgroup.relIndex, hPidx, AddSubgroup.mem_addSubgroupOf] at this
    simpa using this
  have hpB : (p : ℤ) • B.lattice ≤ P.lattice * B.lattice := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have : (p : ℤ) • y = (p : ℂ) * y := by simp
    rw [this]
    exact Submodule.mul_mem_mul hpP hy
  have hmul := AddSubgroup.relIndex_mul_relIndex _ _ _ (show
    ((p : ℤ) • B.lattice).toAddSubgroup ≤ (P.lattice * B.lattice).toAddSubgroup from hpB)
    (show (P.lattice * B.lattice).toAddSubgroup ≤ B.lattice.toAddSubgroup from hle)
  rw [relIndex_smul_lattice B p] at hmul
  have hdvd : (P.lattice * B.lattice).toAddSubgroup.relIndex B.lattice.toAddSubgroup ∣ p ^ 2 :=
    Dvd.intro_left _ hmul
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  refine ⟨hle, ?_⟩
  have hPmod : P.lattice * O = P.lattice := lattice_mul_eq_self hω h𝒪 hP
  have hOmod : O * O = O := by
    have hO : (ofTau ω hω).IsProperIdeal 𝒪 := by
      ext x
      constructor
      · intro hx
        have := hx 1 (by rw [mem_lattice]; exact ⟨1, 0, by simp [ofTau]⟩)
        rw [mul_one] at this
        rw [← SetLike.mem_coe, h𝒪]; exact this
      · intro hx y hy
        have hy' : y ∈ 𝒪 := by rw [← SetLike.mem_coe, h𝒪]; exact hy
        rw [← SetLike.mem_coe, ← h𝒪]; exact 𝒪.mul_mem hx hy'
    exact lattice_mul_eq_self hω h𝒪 hO
  interval_cases k
  · -- index 1: `𝔭𝔟 = 𝔟`, so `𝔭 = 𝒪`
    exfalso
    rw [pow_zero] at hk'
    have hEq : P.lattice * B.lattice = B.lattice :=
      le_antisymm hle (AddSubgroup.relIndex_eq_one.mp hk')
    have : P.lattice = O := mul_cancel hω h𝒪 hB hPmod hOmod (by
      rw [hEq, mul_comm, lattice_mul_eq_self hω h𝒪 hB])
    rw [this, AddSubgroup.relIndex_self] at hPidx
    exact hp.out.one_lt.ne hPidx
  · simpa using hk'
  · exfalso
    have hp2 : (p ^ 2 : ℕ) ≠ 0 := pow_ne_zero 2 hp.out.ne_zero
    have h1 : ((p : ℤ) • B.lattice).toAddSubgroup.relIndex
        (P.lattice * B.lattice).toAddSubgroup = 1 := by
      rw [hk'] at hmul
      exact (Nat.mul_eq_right hp2).mp hmul
    have hEq : P.lattice * B.lattice = (p : ℤ) • B.lattice :=
      le_antisymm (AddSubgroup.relIndex_eq_one.mp h1) hpB
    have hpO : ((p : ℤ) • O) * O = (p : ℤ) • O := by rw [smul_mul_assoc, hOmod]
    have : P.lattice = (p : ℤ) • O := mul_cancel hω h𝒪 hB hPmod hpO (by
      rw [hEq, smul_mul_assoc, mul_comm, lattice_mul_eq_self hω h𝒪 hB])
    rw [this, relIndex_smul_lattice (ofTau ω hω) p] at hPidx
    have h2 : p ^ 2 = p ^ 1 := by rw [pow_one]; exact hPidx
    have := Nat.pow_right_injective hp.out.two_le h2
    omega

end PeriodPair
