/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Data.Set.Density
public import MathlibExt.NumberTheory.ConstantTermLinearRepresentation
public import MathlibExt.NumberTheory.ConstantTermLinearRepresentationStep
public import MathlibExt.NumberTheory.ConstantTermZeroDensity
public import MathlibExt.NumberTheory.LaurentCartierCongruence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear recurrence of constant-term sequences modulo prime powers

We complete Kohen's classification of linear recurrence for constant-term sequences of powers of
Laurent polynomials modulo a prime `p` and modulo prime powers `p ^ a` (`a ≥ 1`), as well as
arbitrary finite combinations of shifted constant terms.

## References

* Nadav Kohen, *A Linear Representation for Constant Term Sequences mod $p^a$ with Applications
  to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
  Theorem 16, Corollary 17, Theorem 33, and Corollary 34.
-/

namespace MetaMathlibExt

@[expose] public section

/-! A Laurent polynomial in `r` variables with coefficients in `R` is an element of
`AddMonoidAlgebra R (Fin r → ℤ)`; its coefficient of `x^j` is `f.coeff j` and its
constant term `ct[f]` is `f.coeff 0`. Kohen's array `a^n_k = coef_{-k}[P^n]` is
`(P ^ n).coeff (-k)`. The paper's index box `T = [-m, m]^r` is
`Fintype.piFinset fun _ => Finset.Icc (-m) m`. Definitions follow Kohen's arXiv
version (arXiv:2503.21988v1, Sections 1, 2 and 5), which matches the journal records. -/

/-- **Linearly recurrent sequence.** A sequence $s = (s_n)_{n \in \mathbb{N}}$ with values in a
set $\alpha$ is linearly recurrent if there is $K \in \mathbb{N}$ such that for all
$i, i' \in \mathbb{N}$ and $\ell \ge 1$ with $s_{i'+t} = s_{i+t}$ for all $t < \ell$, there is $j$
with $0 < j \le K \ell$ and $s_{i'+j+t} = s_{i+t}$ for all $t < \ell$. That is, each occurrence
of a nonempty factor of length $\ell$ is followed by another occurrence starting at most
$K \ell$ positions later.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Definition 1. -/
public def IsLinearlyRecurrentSeq {α : Type*} (s : ℕ → α) : Prop :=
  ∃ K : ℕ, ∀ i ℓ : ℕ, 0 < ℓ → ∀ i', SeqFactorOccursAt s i ℓ i' →
    ∃ j, 0 < j ∧ j ≤ K * ℓ ∧ SeqFactorOccursAt s i ℓ (i' + j)

/-- **Linearly recurrent sequences are uniformly recurrent.** Every linearly recurrent sequence
$s : \mathbb{N} \to \alpha$, with values in any type $\alpha$, is uniformly recurrent.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Definition 1. -/
public theorem IsLinearlyRecurrentSeq.isUniformlyRecurrentSeq {α : Type*} {s : ℕ → α}
    (h : IsLinearlyRecurrentSeq s) : IsUniformlyRecurrentSeq s := by
  obtain ⟨K, hK⟩ := h
  intro i ℓ
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact ⟨1, fun _ _ => ⟨1, one_pos, le_rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩⟩
  · exact ⟨K * ℓ, fun i' hi' => hK i ℓ hℓ i' hi'⟩

/-- **Constant sequences are linearly recurrent.** For every set $\alpha$ and every $c \in \alpha$,
the constant sequence $n \mapsto c$ on $\mathbb{N}$ is linearly recurrent.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Definition 1. -/
public theorem isLinearlyRecurrentSeq_const {α : Type*} (c : α) :
    IsLinearlyRecurrentSeq fun _ : ℕ => c :=
  ⟨1, fun _ ℓ hℓ _ _ => ⟨1, one_pos, by omega, fun _ _ => rfl⟩⟩

end

section Helpers

open AddMonoidAlgebra Filter Finset
open scoped Topology Matrix

private theorem lift_pow_congr {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    {F G : A} (h : (p : A) ∣ F - G) (e : ℕ) :
    (p : A) ^ (e + 1) ∣ F ^ p ^ e - G ^ p ^ e := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    let D := F ^ p ^ e - G ^ p ^ e
    have hd : (p : A) ^ (e + 1) ∣ D := ih
    have hhigh : (p : A) ^ (e + 1 + 1) ∣ D ^ p := by
      obtain ⟨c, hc⟩ := hd
      rw [hc, mul_pow, ← pow_mul]
      exact (pow_dvd_pow _ (by nlinarith [hp.two_le] : e + 1 + 1 ≤ (e + 1) * p)).trans
        (dvd_mul_right ..)
    have hlow : (p : A) ^ (e + 1 + 1) ∣ p * D := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ hd
    have ht := hp.dvd_add_pow_sub_pow_of_dvd D (G ^ p ^ e) hhigh hlow
    simpa only [D, sub_add_cancel, pow_succ p e, pow_mul] using ht

private theorem prime_dilate_coeff {r p : ℕ} (hp : p.Prime)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (i : Fin r → ℤ) :
    (P ^ p).coeff i ≡ (mapDomain (fun j => p • j) P).coeff i [ZMOD p] := by
  classical
  let Q : AddMonoidAlgebra ℤ (Fin r → ℤ) := single (-i) 1
  have h := constantTerm_pow_mul_modEq_laurentCartier hp P Q 1 0
  simp only [mul_one, add_zero, pow_one, pow_zero, one_mul] at h
  have hcart : (mapDomain (fun j => p • j) P * Q).coeff 0 = (P * laurentCartier p Q).coeff 0 := by
    simp [coeff_mul_apply_left, Finsupp.sum_mapDomain_index, add_mul,
      coeff_laurentCartier hp.ne_zero]
  rw [← hcart] at h
  simpa [Q] using h

private theorem scalar_dvd_of_coeff_dvd {r p : ℕ} (F : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (h : ∀ j, (p : ℤ) ∣ F.coeff j) : (p : AddMonoidAlgebra ℤ (Fin r → ℤ)) ∣ F := by
  let G : AddMonoidAlgebra ℤ (Fin r → ℤ) :=
    .ofCoeff (F.coeff.mapRange (· / (p : ℤ)) (by simp))
  refine ⟨G, ?_⟩
  ext j
  rw [coeff_natCast_mul]
  change F.coeff j = (p : ℤ) * (F.coeff j / p)
  rw [mul_comm, Int.ediv_mul_cancel (h j)]

private theorem power_dilate_congr {r p : ℕ} (hp : p.Prime) (e : ℕ)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (j : Fin r → ℤ) :
    ((P ^ p ^ e) ^ p).coeff j ≡ (mapDomain (fun i => p • i) (P ^ p ^ e)).coeff j
      [ZMOD (p : ℤ) ^ (e + 1)] := by
  let A := AddMonoidAlgebra ℤ (Fin r → ℤ)
  let dilate := mapDomainRingHom ℤ (nsmulAddMonoidHom (α := Fin r → ℤ) p)
  have hdiv : (p : A) ∣ P ^ p - dilate P := by
    apply scalar_dvd_of_coeff_dvd
    intro i
    rw [coeff_sub, Finsupp.sub_apply]
    exact Int.modEq_iff_dvd.mp (prime_dilate_coeff hp P i).symm
  obtain ⟨C, hc⟩ := lift_pow_congr hp hdiv e
  have h := congrArg (fun F : A => F.coeff j) hc
  rw [coeff_sub, Finsupp.sub_apply, ← map_pow, ← pow_mul, Nat.mul_comm p, pow_mul] at h
  rw [show (p : A) ^ (e + 1) = ((p ^ (e + 1) : ℕ) : A) by simp, coeff_natCast_mul] at h
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  exact ⟨C.coeff j, by simpa [dilate] using h⟩

private theorem coeff_zero_pow_prime_pow {r p : ℕ} (hp : p.Prime) (e : ℕ)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) : (P ^ p ^ e).coeff 0 ≡ P.coeff 0 [ZMOD p] := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul]
    apply (prime_dilate_coeff hp _ 0).trans
    convert ih using 1
    change Finsupp.mapDomain (fun j : Fin r → ℤ => p • j) (P ^ p ^ e).coeff 0 = _
    simpa only [smul_zero] using Finsupp.mapDomain_apply_of_injective
      (smul_right_injective (Fin r → ℤ) hp.ne_zero) (P ^ p ^ e).coeff 0

private theorem hasDensity_one_iff_compl_zero {S : Set ℕ} :
    S.HasDensity 1 ↔
      Tendsto (fun N : ℕ => ((Sᶜ ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0) := by
  rw [Set.hasDensity_nat_iff]
  have hpart (N : ℕ) : (S ∩ Set.Iio N).ncard + (Sᶜ ∩ Set.Iio N).ncard = N := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iio N) S (Set.finite_Iio N)
    rw [Set.inter_comm (Set.Iio N) S, Set.sdiff_eq, Set.inter_comm (Set.Iio N) Sᶜ,
      Set.ncard_Iio_nat] at h
    exact h
  have hrel : ∀ᶠ N : ℕ in atTop,
      ((S ∩ Set.Iio N).ncard : ℝ) / N = 1 - ((Sᶜ ∩ Set.Iio N).ncard : ℝ) / N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hsum : ((S ∩ Set.Iio N).ncard : ℝ) + ((Sᶜ ∩ Set.Iio N).ncard : ℝ) = N := by
      exact_mod_cast hpart N
    have hN' : (N : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  constructor
  · intro hS
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hS
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [hrel] with N hN
    linarith
  · intro hC
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hC
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hrel] with N hN
    exact hN.symm

private theorem hasDensity_one_inter {S₁ S₂ : Set ℕ}
    (h₁ : S₁.HasDensity 1) (h₂ : S₂.HasDensity 1) : (S₁ ∩ S₂).HasDensity 1 := by
  rw [hasDensity_one_iff_compl_zero] at h₁ h₂ ⊢
  have hsum : Tendsto (fun N : ℕ =>
      ((S₁ᶜ ∩ Set.Iio N).ncard : ℝ) / N +
        ((S₂ᶜ ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0) := by
    simpa using h₁.add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun N => by positivity) (fun N => ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hsub : (S₁ ∩ S₂)ᶜ ∩ Set.Iio N ⊆
      (S₁ᶜ ∩ Set.Iio N) ∪ (S₂ᶜ ∩ Set.Iio N) := by
    intro n hn
    rw [Set.compl_inter, Set.union_inter_distrib_right] at hn
    exact hn
  have hfin : ((S₁ᶜ ∩ Set.Iio N) ∪ (S₂ᶜ ∩ Set.Iio N)).Finite :=
    ((Set.finite_Iio N).subset Set.inter_subset_right).union
      ((Set.finite_Iio N).subset Set.inter_subset_right)
  have hle : ((S₁ ∩ S₂)ᶜ ∩ Set.Iio N).ncard ≤
      (S₁ᶜ ∩ Set.Iio N).ncard + (S₂ᶜ ∩ Set.Iio N).ncard :=
    (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
  exact_mod_cast hle

private theorem hasDensity_one_iInter {ι : Type*} [Finite ι] (S : ι → Set ℕ)
    (hS : ∀ i, (S i).HasDensity 1) : (⋂ i, S i).HasDensity 1 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hfin (s : Finset ι) : (⋂ i ∈ s, S i).HasDensity 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      have heq : (⋂ i ∈ insert a s, S i) = S a ∩ ⋂ i ∈ s, S i := by ext n; simp
      rw [heq]
      exact hasDensity_one_inter (hS a) ih
  simpa using hfin Finset.univ

private theorem hasDensity_one_of_blocks {B : ℕ} (hB : 0 < B) {S T : Set ℕ}
    (hS : S.HasDensity 1) (hST : ∀ m ∈ S, ∀ c < B, B * m + c ∈ T) : T.HasDensity 1 := by
  rw [hasDensity_one_iff_compl_zero] at hS ⊢
  have hq : Tendsto (fun N : ℕ => N / B + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M => ⟨B * M, fun N hN => by
      have : M ≤ N / B := (Nat.le_div_iff_mul_le hB).mpr (by simpa [Nat.mul_comm] using hN)
      omega⟩
  have hS' : Tendsto
      (fun N : ℕ => ((Sᶜ ∩ Set.Iio (N / B + 1)).ncard : ℝ) / (N / B + 1 : ℕ))
      atTop (𝓝 0) := hS.comp hq
  have hlim : Tendsto (fun N : ℕ =>
      (2 : ℝ) * (((Sᶜ ∩ Set.Iio (N / B + 1)).ncard : ℝ) / (N / B + 1 : ℕ)))
      atTop (𝓝 0) := by
    simpa using hS'.const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop B] with N hN
  have hcard : (Tᶜ ∩ Set.Iio N).ncard ≤ B * (Sᶜ ∩ Set.Iio (N / B + 1)).ncard := by
    let f : ℕ × ℕ → ℕ := fun x => B * x.1 + x.2
    have hsub : Tᶜ ∩ Set.Iio N ⊆ f '' ((Sᶜ ∩ Set.Iio (N / B + 1)) ×ˢ Set.Iio B) := by
      intro n ⟨hnT, hnN⟩
      refine ⟨(n / B, n % B), ⟨⟨?_, ?_⟩, Nat.mod_lt n hB⟩, Nat.div_add_mod n B⟩
      · intro hmS
        exact hnT (Nat.div_add_mod n B ▸ hST (n / B) hmS (n % B) (Nat.mod_lt n hB))
      · change n / B < N / B + 1
        have : n / B ≤ N / B := Nat.div_le_div_right (le_of_lt hnN)
        omega
    have hfin : ((Sᶜ ∩ Set.Iio (N / B + 1)) ×ˢ Set.Iio B).Finite :=
      ((Set.finite_Iio _).subset Set.inter_subset_right).prod (Set.finite_Iio B)
    calc
      (Tᶜ ∩ Set.Iio N).ncard ≤ (f '' ((Sᶜ ∩ Set.Iio (N / B + 1)) ×ˢ Set.Iio B)).ncard :=
        Set.ncard_le_ncard hsub (hfin.image f)
      _ ≤ ((Sᶜ ∩ Set.Iio (N / B + 1)) ×ˢ Set.Iio B).ncard := Set.ncard_image_le hfin
      _ = (Sᶜ ∩ Set.Iio (N / B + 1)).ncard * (Set.Iio B).ncard := Set.ncard_prod
      _ = B * (Sᶜ ∩ Set.Iio (N / B + 1)).ncard := by rw [Set.ncard_Iio_nat, Nat.mul_comm]
  have hBN : B * (N / B + 1) ≤ 2 * N := by
    have h1 : B * (N / B) ≤ N := Nat.mul_div_le N B
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hBN' : (B : ℝ) * ((N / B + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hBN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (hB.trans_le hN)
  have hqpos : (0 : ℝ) < ((N / B + 1 : ℕ) : ℝ) := by positivity
  calc
    ((Tᶜ ∩ Set.Iio N).ncard : ℝ) / N ≤
        ((B : ℝ) * ((Sᶜ ∩ Set.Iio (N / B + 1)).ncard : ℝ)) / N := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      exact_mod_cast hcard
    _ ≤ (2 : ℝ) *
        (((Sᶜ ∩ Set.Iio (N / B + 1)).ncard : ℝ) / ((N / B + 1 : ℕ) : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hNpos hqpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Sᶜ ∩ Set.Iio (N / B + 1)).ncard]

private theorem exists_run_of_hasDensity_one {T : Set ℕ} (hT : T.HasDensity 1) (L : ℕ) :
    ∃ i : ℕ, ∀ t < L, i + t ∈ T := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨0, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  by_contra hno
  push Not at hno
  have hC := hasDensity_one_iff_compl_zero.mp hT
  have hbound : ∀ M : ℕ, M ≤ (Tᶜ ∩ Set.Iio (M * L)).ncard := by
    intro M
    have hpick : ∀ k < M, ∃ t < L, k * L + t ∈ Tᶜ := fun k _ => hno (k * L)
    choose t htL htT using hpick
    let g : ℕ → ℕ := fun k => if hk : k < M then k * L + t k hk else 0
    have hinj : Set.InjOn g (Finset.range M : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      have h1 : k₁ < M := Finset.mem_range.mp hk₁
      have h2 : k₂ < M := Finset.mem_range.mp hk₂
      simp only [g, dite_eq_left h1, dite_eq_left h2] at hEq
      have ht1 := htL k₁ h1
      have ht2 := htL k₂ h2
      have hdiv := congrArg (· / L) hEq
      rw [Nat.mul_comm k₁ L, Nat.mul_comm k₂ L, Nat.mul_add_div hL, Nat.mul_add_div hL,
        Nat.div_eq_of_lt ht1, Nat.div_eq_of_lt ht2, Nat.add_zero, Nat.add_zero] at hdiv
      exact hdiv
    have hsub :
        (((Finset.range M).image g : Finset ℕ) : Set ℕ) ⊆ Tᶜ ∩ Set.Iio (M * L) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hk' : k < M := Finset.mem_range.mp hk
      simp only [g, dite_eq_left hk']
      refine ⟨htT k hk', ?_⟩
      calc
        k * L + t k hk' < k * L + L := Nat.add_lt_add_left (htL k hk') _
        _ = (k + 1) * L := by rw [Nat.succ_mul]
        _ ≤ M * L := Nat.mul_le_mul_right L hk'
    calc
      M = (Finset.range M).card := (Finset.card_range M).symm
      _ = ((Finset.range M).image g).card := (Finset.card_image_of_injOn hinj).symm
      _ = (((Finset.range M).image g : Finset ℕ) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (Tᶜ ∩ Set.Iio (M * L)).ncard :=
        Set.ncard_le_ncard hsub ((Set.finite_Iio _).subset Set.inter_subset_right)
  have hmul : Tendsto (fun M : ℕ => M * L) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨N, fun M hM => hM.trans (Nat.le_mul_of_pos_right M hL)⟩
  have hsub := hC.comp hmul
  have hge : ∀ᶠ M : ℕ in atTop,
      (1 : ℝ) / L ≤ ((Tᶜ ∩ Set.Iio (M * L)).ncard : ℝ) / (M * L : ℕ) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hle : (M : ℝ) ≤ ((Tᶜ ∩ Set.Iio (M * L)).ncard : ℝ) := by exact_mod_cast hbound M
    rw [Nat.cast_mul, div_le_div_iff₀ hL' (mul_pos hM' hL')]
    nlinarith
  have h0 := ge_of_tendsto hsub hge
  have hpos : (0 : ℝ) < 1 / L := one_div_pos.mpr (by exact_mod_cast hL)
  linarith

private theorem eq_const_of_const_runs {α : Type*} (s : ℕ → α) (c : α)
    (hrec : IsUniformlyRecurrentSeq s) (hruns : ∀ L : ℕ, ∃ i, ∀ t < L, s (i + t) = c)
    (n : ℕ) : s n = c := by
  obtain ⟨C, hC⟩ := hrec n 1
  have cover (k : ℕ) : ∃ j, n + k ≤ j ∧ j ≤ n + k + C ∧ s j = s n := by
    induction k with
    | zero => exact ⟨n, by omega, by omega, rfl⟩
    | succ k ih =>
      obtain ⟨j, hj, hj', heq⟩ := ih
      by_cases h : n + (k + 1) ≤ j
      · exact ⟨j, h, by omega, heq⟩
      · obtain ⟨u, hu, hu', hnext⟩ := hC j (by
          intro t ht
          have : t = 0 := by omega
          simpa [this] using heq)
        exact ⟨j + u, by omega, by omega, by simpa using hnext 0 (by decide)⟩
  obtain ⟨i, hi⟩ := hruns (n + C + 1)
  obtain ⟨j, hj, hj', heq⟩ := cover i
  have hc := hi (j - i) (by omega)
  rwa [show i + (j - i) = j by omega, heq] at hc

-- When no power of `P` has constant term divisible by `p`, any combination of shifted
-- constant terms modulo `p ^ (e + 1)` is linearly recurrent.
private theorem isLinearlyRecurrentSeq_combination_mod_primePow_of_forall_not_dvd
    {r p e ℓ : ℕ} {X : Type*} (hp : p.Prime) (P : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (F : (Fin ℓ → ZMod (p ^ (e + 1))) → X) (k : Fin ℓ → ℕ)
    (Q : Fin ℓ → AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hP : ∀ n, ¬ (p : ℤ) ∣ (P ^ n).coeff 0) :
    IsLinearlyRecurrentSeq
      (fun n => F fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod (p ^ (e + 1)))) := by
  classical
  let a := e + 1
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let Pt : AddMonoidAlgebra ℤ (Fin r → ℤ) := P ^ p ^ e
  have hPt : ∀ j, (Pt ^ p).coeff j ≡
      (AddMonoidAlgebra.mapDomain (fun i => p • i) Pt).coeff j [ZMOD (p : ℤ) ^ a] :=
    power_dilate_congr hp e P
  have hPt_nz : ∀ n, ¬ (p : ℤ) ∣ (Pt ^ n).coeff 0 := by
    intro n hd
    have heq : Pt ^ n = (P ^ n) ^ p ^ e := by
      dsimp [Pt]
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [heq] at hd
    exact hP n ((coeff_zero_pow_prime_pow hp e (P ^ n)).dvd_iff.mp hd)
  let Q' (i : Fin ℓ) : AddMonoidAlgebra ℤ (Fin r → ℤ) := P ^ (k i) * Q i
  let M : ℕ := max (laurentDeg Pt)
    (Finset.univ.sup fun i : Fin ℓ =>
      Finset.univ.sup fun c : Fin (p ^ e) => laurentDeg (P ^ (c : ℕ) * Q' i))
  have hM_Pt : laurentDeg Pt ≤ M + 1 := (le_max_left ..).trans (Nat.le_succ _)
  let T := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(M : ℤ)) M)
  let z : ↥T := ⟨0, by simp [T]⟩
  let V (n : ℕ) (v : ↥T) : ZMod (p ^ a) := (Pt ^ n).coeff (-v.val)
  let A (d : ℕ) : Matrix (↥T) (↥T) (ZMod (p ^ a)) :=
    Matrix.of fun u v => (Pt ^ d).coeff (p • v.val - u.val)
  have step (n d : ℕ) (hd : d < p) : A d *ᵥ V n = V (p * n + d) := by
    funext u
    have h := (ZMod.intCast_eq_intCast_iff _ _ (p ^ a)).mpr
      (by exact_mod_cast
        coeff_tilde_pow_modEq_sum_gamma_mul_V hp Pt hPt M hM_Pt d hd n u u.property)
    change (∑ v : ↥T, ((Pt ^ d).coeff (p • v.val - u.val) : ZMod (p ^ a)) *
      ((Pt ^ n).coeff (-v.val) : ZMod (p ^ a))) = V (p * n + d) u
    rw [Finset.sum_coe_sort T (fun v => ((Pt ^ d).coeff (p • v - u.val) : ZMod (p ^ a)) *
      ((Pt ^ n).coeff (-v) : ZMod (p ^ a)))]
    simpa only [V, Int.cast_sum, Int.cast_mul] using h.symm
  have initial : V 0 = Pi.single z 1 := by
    funext u
    dsimp only [V]
    rw [pow_zero, one_def, coeff_single, Finsupp.single_apply, Pi.single_apply]
    by_cases hu : u = z
    · subst hu
      simp [z]
    · have hne : (0 : Fin r → ℤ) ≠ -u.val := by
        intro h
        apply hu
        apply Subtype.ext
        exact (neg_eq_zero.mp h.symm)
      simp [hu, hne]
  let W : ℕ → ℕ → Matrix (↥T) (↥T) (ZMod (p ^ a)) :=
    Nat.rec (fun _ => 1) (fun _ G j => A (j % p) * G (j / p))
  have word (s j n : ℕ) (hj : j < p ^ s) : W s j *ᵥ V n = V (p ^ s * n + j) := by
    induction s generalizing j with
    | zero =>
      have : j = 0 := by simpa using hj
      subst j
      change (1 : Matrix (↥T) (↥T) (ZMod (p ^ a))) *ᵥ V n = _
      simp
    | succ s ih =>
      have hj' : j / p < p ^ s :=
        (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_succ] using hj)
      change (A (j % p) * W s (j / p)) *ᵥ V n = _
      rw [← Matrix.mulVec_mulVec, ih _ hj', step _ _ (Nat.mod_lt j hp.pos)]
      congr 1
      calc
        p * (p ^ s * n + j / p) + j % p = (p ^ s * p) * n + (j % p + p * (j / p)) := by ring
        _ = p ^ (s + 1) * n + j := by rw [Nat.mod_add_div, pow_succ]
  -- Equal state vectors `V m₁ = V m₂` force equal outputs on the block of width `p^e`.
  have output_eq_of_V_eq {m₁ m₂ : ℕ} (hV : V m₁ = V m₂) {c : ℕ} (hc : c < p ^ e) :
      F (fun i => ((P ^ (p ^ e * m₁ + c + k i) * Q i).coeff 0 : ZMod (p ^ a))) =
        F (fun i => ((P ^ (p ^ e * m₂ + c + k i) * Q i).coeff 0 : ZMod (p ^ a))) := by
    congr 1
    funext i
    let R : AddMonoidAlgebra ℤ (Fin r → ℤ) := P ^ c * Q' i
    have hR : laurentDeg R ≤ M := by
      have h1 : laurentDeg R ≤
          Finset.univ.sup (fun c' : Fin (p ^ e) => laurentDeg (P ^ (c' : ℕ) * Q' i)) :=
        Finset.le_sup (f := fun c' : Fin (p ^ e) => laurentDeg (P ^ (c' : ℕ) * Q' i))
          (Finset.mem_univ (⟨c, hc⟩ : Fin (p ^ e)))
      have h2 := Finset.le_sup (f := fun i' : Fin ℓ =>
          Finset.univ.sup (fun c' : Fin (p ^ e) => laurentDeg (P ^ (c' : ℕ) * Q' i')))
        (Finset.mem_univ i)
      exact (h1.trans h2).trans (le_max_right ..)
    have hrewrite (m : ℕ) : P ^ (p ^ e * m + c + k i) * Q i = Pt ^ m * R := by
      dsimp [Pt, R, Q']
      rw [pow_add, pow_add, pow_mul]
      ring
    rw [hrewrite m₁, hrewrite m₂]
    simp only [coeff_mul_apply_right, Finsupp.sum, zero_add, Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl
    intro v hv
    have hvT : v ∈ T := by
      apply Fintype.mem_piFinset.mpr
      intro j
      have hj := (laurentDeg_le_iff R M).1 hR v hv j
      exact Finset.mem_Icc.mpr (by omega)
    have hVv := congrFun hV ⟨v, hvT⟩
    change ((Pt ^ m₁).coeff (-v) : ZMod (p ^ a)) = ((Pt ^ m₂).coeff (-v) : ZMod (p ^ a)) at hVv
    rw [hVv]
  obtain ⟨t₀, ht₀⟩ := exists_sigma_pow_V_contains_V_zero_tilde hp Pt hPt M hM_Pt
  have hreturn (n : ℕ) : ∃ u < p ^ t₀, V (p ^ t₀ * n + u) = V 0 := by
    obtain ⟨u, hu, hvu⟩ := ht₀ n (hPt_nz n)
    refine ⟨u, hu, ?_⟩
    rw [initial]
    funext v
    have h := (ZMod.intCast_eq_intCast_iff _ _ (p ^ a)).mpr (by exact_mod_cast hvu v.val v.property)
    dsimp only [V]
    rw [Pi.single_apply]
    by_cases hv : v = z
    · subst hv
      simpa [z] using h
    · have hv0 : v.val ≠ 0 := fun h0 => hv (Subtype.ext h0)
      simpa [hv, hv0] using h
  -- Every pair `(V q, V (q + 1))` occurs inside a fixed initial prefix `[0, p ^ R)`.
  let State := ↥T → ZMod (p ^ a)
  let rep (pair : State × State) : ℕ :=
    if h : ∃ q : ℕ, (V q, V (q + 1)) = pair then h.choose else 0
  let R : ℕ := Finset.univ.sup rep + 1
  have hpair_occ (q : ℕ) :
      ∃ q₀ : ℕ, q₀ + 1 < p ^ R ∧ V q₀ = V q ∧ V (q₀ + 1) = V (q + 1) := by
    let pair : State × State := (V q, V (q + 1))
    have hex : ∃ q' : ℕ, (V q', V (q' + 1)) = pair := ⟨q, rfl⟩
    let q₀ := rep pair
    have hq₀_eq : (V q₀, V (q₀ + 1)) = pair := by
      simpa only [q₀, rep, dite_eq_left hex] using hex.choose_spec
    have hq₀_le : q₀ ≤ Finset.univ.sup rep :=
      Finset.le_sup (f := rep) (Finset.mem_univ pair)
    have hq₀_lt : q₀ + 1 < p ^ R :=
      (Nat.add_le_add_right hq₀_le 1).trans_lt (Nat.lt_pow_self hp.one_lt)
    exact ⟨q₀, hq₀_lt, Prod.mk.inj hq₀_eq |>.1, Prod.mk.inj hq₀_eq |>.2⟩
  -- For every `q`, there is a bounded positive shift `Δ` preserving both `V q` and `V (q + 1)`.
  have hshift (q : ℕ) : ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ 3 * p ^ (R + t₀) ∧
      V (q + Δ) = V q ∧ V (q + 1 + Δ) = V (q + 1) := by
    obtain ⟨q₀, hq₀, hV0, hV1⟩ := hpair_occ q
    let D := p ^ (R + t₀)
    have hD : 0 < D := pow_pos hp.pos _
    let n := q / D + 1
    obtain ⟨u, hu, hVu⟩ := hreturn n
    let N := p ^ t₀ * n + u
    have hq_lt : q < p ^ R * N := by
      have h1 : q < D * n := by
        dsimp [n]
        rw [Nat.mul_add, Nat.mul_one]
        exact (Nat.lt_div_mul_add hD).trans_le (by rw [Nat.mul_comm])
      have h2 : D * n ≤ p ^ R * N := by
        dsimp [D, N]
        rw [pow_add, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      exact h1.trans_le h2
    let Δ := p ^ R * N + q₀ - q
    have hadd : q + Δ = p ^ R * N + q₀ := by omega
    have hadd1 : q + 1 + Δ = p ^ R * N + (q₀ + 1) := by omega
    refine ⟨Δ, by omega, ?_, ?_, ?_⟩
    · have hDn : D * n ≤ q + D := by
        dsimp [n]
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_right (Nat.mul_div_le q D) D
      have hbound : p ^ R * N + q₀ ≤ q + 3 * D := by
        have hD_eq : D = p ^ R * p ^ t₀ := pow_add p R t₀
        have hu' : p ^ R * u ≤ D := by
          rw [hD_eq]
          exact Nat.mul_le_mul_left _ hu.le
        have hq₀' : q₀ ≤ D := by
          have : p ^ R ≤ D := Nat.pow_le_pow_right hp.pos (Nat.le_add_right R t₀)
          omega
        have hRN : p ^ R * N = D * n + p ^ R * u := by
          dsimp [N]
          rw [hD_eq, Nat.mul_add, Nat.mul_assoc]
        omega
      omega
    · rw [hadd, ← word R q₀ N (by omega), hVu, word R q₀ 0 (by omega), Nat.mul_zero,
        Nat.zero_add, hV0]
    · rw [hadd1, ← word R (q₀ + 1) N hq₀, hVu, word R (q₀ + 1) 0 hq₀, Nat.mul_zero,
        Nat.zero_add, hV1]
  refine ⟨3 * p ^ (e + 1 + R + t₀), fun i L hL i' hi' => ?_⟩
  let s := Nat.log p L + 1
  have hLs : L < p ^ s := Nat.lt_pow_succ_log_self hp.one_lt L
  have hsL : p ^ s ≤ p * L := by
    dsimp [s]
    rw [pow_succ']
    exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p hL.ne')
  let B := p ^ (s + e)
  have hB : 0 < B := pow_pos hp.pos _
  have hLB : L < B := hLs.trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_add_right s e))
  let q := i' / B
  let r₀ := i' % B
  have hi'_eq : B * q + r₀ = i' := Nat.div_add_mod i' B
  have hr₀ : r₀ < B := Nat.mod_lt i' hB
  obtain ⟨Δ, hΔ_pos, hΔ_le, hVq, hVq1⟩ := hshift q
  refine ⟨B * Δ, Nat.mul_pos hB hΔ_pos, ?_, ?_⟩
  · calc
      B * Δ ≤ (p ^ e * (p * L)) * (3 * p ^ (R + t₀)) := by
        apply Nat.mul_le_mul _ hΔ_le
        dsimp [B]
        rw [pow_add, Nat.mul_comm (p ^ s)]
        exact Nat.mul_le_mul_left _ hsL
      _ = 3 * p ^ (e + 1 + R + t₀) * L := by
        have hpow : p ^ e * p * p ^ (R + t₀) = p ^ (e + 1 + R + t₀) := by
          rw [← pow_succ, ← pow_add]
          congr 1
          omega
        calc
          p ^ e * (p * L) * (3 * p ^ (R + t₀)) = 3 * (p ^ e * p * p ^ (R + t₀)) * L := by ring
          _ = 3 * p ^ (e + 1 + R + t₀) * L := by rw [hpow]
  · intro t ht
    rw [← hi' t ht]
    have hblock {m : ℕ} (hm : V (m + Δ) = V m) {y : ℕ} (hy : y < B) :
        F (fun idx => ((P ^ (B * (m + Δ) + y + k idx) * Q idx).coeff 0 : ZMod (p ^ a))) =
          F (fun idx => ((P ^ (B * m + y + k idx) * Q idx).coeff 0 : ZMod (p ^ a))) := by
      have hpe : 0 < p ^ e := pow_pos hp.pos e
      let y₁ := y / p ^ e
      let c := y % p ^ e
      have hy_eq : p ^ e * y₁ + c = y := Nat.div_add_mod y (p ^ e)
      have hc : c < p ^ e := Nat.mod_lt y hpe
      have hy₁ : y₁ < p ^ s := by
        dsimp [y₁]
        rw [Nat.div_lt_iff_lt_mul hpe, ← pow_add]
        exact hy
      have hV' : V (p ^ s * (m + Δ) + y₁) = V (p ^ s * m + y₁) := by
        rw [← word s y₁ (m + Δ) hy₁, hm, word s y₁ m hy₁]
      have hidx (x : ℕ) : B * x + y = p ^ e * (p ^ s * x + y₁) + c := by
        dsimp [B]
        rw [pow_add, ← hy_eq]
        ring
      rw [hidx (m + Δ), hidx m]
      exact output_eq_of_V_eq hV' hc
    by_cases hlt : r₀ + t < B
    · have h1 : i' + B * Δ + t = B * (q + Δ) + (r₀ + t) := by rw [← hi'_eq]; ring
      have h2 : i' + t = B * q + (r₀ + t) := by rw [← hi'_eq]; ring
      rw [h1, h2]
      exact hblock hVq hlt
    · have hy : r₀ + t - B < B := by omega
      have h1 : i' + B * Δ + t = B * (q + 1 + Δ) + (r₀ + t - B) := by
        have : B * (q + 1 + Δ) + (r₀ + t - B) = B * q + r₀ + B * Δ + t := by
          have : B ≤ r₀ + t := Nat.le_of_not_lt hlt
          have hmul : B * (q + 1 + Δ) = B * q + B + B * Δ := by ring
          omega
        rw [this, hi'_eq]
      have h2 : i' + t = B * (q + 1) + (r₀ + t - B) := by
        have : B * (q + 1) + (r₀ + t - B) = B * q + r₀ + t := by
          have : B ≤ r₀ + t := Nat.le_of_not_lt hlt
          have hmul : B * (q + 1) = B * q + B := by ring
          omega
        rw [this, hi'_eq]
      rw [h1, h2]
      exact hblock hVq1 hy

private theorem combination_mod_primePow_aux {r p a ℓ : ℕ} {X : Type*} (hp : p.Prime)
    (ha : 0 < a) (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (F : (Fin ℓ → ZMod (p ^ a)) → X)
    (k : Fin ℓ → ℕ) (Q : Fin ℓ → AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hb : ∃ n, F (fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod (p ^ a))) ≠ F 0) :
    (IsLinearlyRecurrentSeq
        (fun n => F fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod (p ^ a))) ↔
        ∀ n, ¬ (p : ℤ) ∣ (P ^ n).coeff 0) ∧
      ((∃ n, (p : ℤ) ∣ (P ^ n).coeff 0) →
        ({n : ℕ | F (fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod (p ^ a))) = F 0} :
          Set ℕ).HasDensity 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let b (n : ℕ) : X := F (fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod (p ^ (e + 1))))
  have hdens : (∃ n, (p : ℤ) ∣ (P ^ n).coeff 0) →
      ({n : ℕ | b n = F 0} : Set ℕ).HasDensity 1 := by
    rintro ⟨w, hw⟩
    let Pt : AddMonoidAlgebra ℤ (Fin r → ℤ) := P ^ p ^ e
    have hPt : ∀ j, (Pt ^ p).coeff j ≡
        (AddMonoidAlgebra.mapDomain (fun i => p • i) Pt).coeff j [ZMOD (p : ℤ) ^ (e + 1)] :=
      power_dilate_congr hp e P
    have hPt_w : ∃ n₀, (p : ℤ) ∣ (Pt ^ n₀).coeff 0 := by
      refine ⟨w, ?_⟩
      have heq : Pt ^ w = (P ^ w) ^ p ^ e := by
        dsimp [Pt]
        rw [← pow_mul, Nat.mul_comm, pow_mul]
      rw [heq]
      exact (coeff_zero_pow_prime_pow hp e (P ^ w)).dvd_iff.mpr hw
    let S (ic : Fin ℓ × Fin (p ^ e)) : Set ℕ :=
      {m : ℕ | (p : ℤ) ^ (e + 1) ∣
        (Pt ^ m * (P ^ (ic.2 : ℕ) * (P ^ k ic.1 * Q ic.1))).coeff 0}
    have hS : ∀ ic, (S ic).HasDensity 1 := fun ic =>
      constantTerm_tilde_zero_density hp Pt hPt hPt_w (P ^ (ic.2 : ℕ) * (P ^ k ic.1 * Q ic.1))
    have hI : (⋂ ic, S ic).HasDensity 1 := hasDensity_one_iInter S hS
    refine hasDensity_one_of_blocks (pow_pos hp.pos e) hI fun m hm c hc => ?_
    change b (p ^ e * m + c) = F 0
    dsimp only [b]
    congr 1
    funext i
    have hm_ic := Set.mem_iInter.mp hm (i, ⟨c, hc⟩)
    have heq : P ^ (p ^ e * m + c + k i) * Q i = Pt ^ m * (P ^ c * (P ^ k i * Q i)) := by
      dsimp [Pt]
      rw [pow_add, pow_add, pow_mul]
      ring
    rw [heq]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (e + 1))).mpr (by exact_mod_cast hm_ic)
  refine ⟨⟨fun hlin => ?_, fun hP =>
    isLinearlyRecurrentSeq_combination_mod_primePow_of_forall_not_dvd hp P F k Q hP⟩, hdens⟩
  intro n hn
  have hT := hdens ⟨n, hn⟩
  obtain ⟨m, hm⟩ := hb
  exact hm (eq_const_of_const_runs b (F 0) hlin.isUniformlyRecurrentSeq
    (exists_run_of_hasDensity_one hT) m)

end Helpers

@[expose] public section

/-! ### Section 4: classification mod `p` -/


/-- **Linear recurrence of constant terms modulo $p$.** Let $p$ be a prime and let $P, Q$ be
Laurent polynomials with integer coefficients in $r$ variables; write $\operatorname{ct}[f]$ for
the constant term of $f$. Suppose $p \nmid \operatorname{ct}[P^n Q]$ for some $n \in \mathbb{N}$.
Then the sequence $u_n = \operatorname{ct}[P^n Q] \bmod p$ is linearly recurrent if and only if
$p \nmid \operatorname{ct}[P^n]$ for all $n \in \mathbb{N}$, and if $u$ is not linearly recurrent,
then the set of $n$ with $p \mid \operatorname{ct}[P^n Q]$ has natural density $1$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Theorem 16 (`jis-2026-26.4.2-thm-16`). -/
public theorem isLinearlyRecurrentSeq_constantTerm_mod_prime_iff {r p : ℕ}
    (hp : p.Prime) (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hQ : ∃ n, ¬ (p : ℤ) ∣ (P ^ n * Q).coeff 0) :
    (IsLinearlyRecurrentSeq (fun n => ((P ^ n * Q).coeff 0 : ZMod p)) ↔
        ∀ n, ¬ (p : ℤ) ∣ (P ^ n).coeff 0) ∧
      (¬ IsLinearlyRecurrentSeq (fun n => ((P ^ n * Q).coeff 0 : ZMod p)) →
        ({n : ℕ | (p : ℤ) ∣ (P ^ n * Q).coeff 0} : Set ℕ).HasDensity 1) := by
  have h := combination_mod_primePow_aux (a := 1) (ℓ := 1) hp Nat.one_pos P
    (fun v : Fin 1 → ZMod (p ^ 1) => ((v 0).cast : ZMod p)) (fun _ => 0) (fun _ => Q) (by
      obtain ⟨n, hn⟩ := hQ
      refine ⟨n, ?_⟩
      simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hn)
  have hseq : (fun n => ((P ^ (n + 0) * Q).coeff 0 : ZMod (p ^ 1)).cast) =
      (fun n => ((P ^ n * Q).coeff 0 : ZMod p)) := by
    funext n
    simp
  rw [hseq] at h
  refine ⟨h.1, fun hnot => ?_⟩
  have hex : ∃ n, (p : ℤ) ∣ (P ^ n).coeff 0 := by
    by_contra hall
    push Not at hall
    exact hnot (h.1.mpr hall)
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h.2 hex

/-- **Linear recurrence of combinations of constant terms modulo $p$.** Let $p$ be a prime, let
$P, Q_1, \dots, Q_\ell$ be Laurent polynomials with integer coefficients in $r$ variables, let
$k_1, \dots, k_\ell \in \mathbb{N}$, and let $F \colon (\mathbb{Z}/p\mathbb{Z})^\ell \to X$ be a
map to a set $X$. Write $\operatorname{ct}[f]$ for the constant term of $f$ and, for
$n \in \mathbb{N}$, let
$b_n = F(\operatorname{ct}[P^{n+k_1} Q_1] \bmod p, \dots,
\operatorname{ct}[P^{n+k_\ell} Q_\ell] \bmod p)$.
Suppose $b_n \ne F(0, \dots, 0)$ for some $n$. Then $(b_n)$ is linearly recurrent if and only if
$p \nmid \operatorname{ct}[P^n]$ for all $n \in \mathbb{N}$, and if $p \mid \operatorname{ct}[P^n]$
for some $n$, then the set of $n$ with $b_n = F(0, \dots, 0)$ has natural density $1$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Corollary 17 (`jis-2026-26.4.2-cor-17`). -/
public theorem isLinearlyRecurrentSeq_combination_mod_prime_iff {r p ℓ : ℕ}
    {X : Type*} (hp : p.Prime) (P : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (F : (Fin ℓ → ZMod p) → X) (k : Fin ℓ → ℕ)
    (Q : Fin ℓ → AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hb : ∃ n, F (fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod p)) ≠ F 0) :
    (IsLinearlyRecurrentSeq (fun n => F fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod p)) ↔
        ∀ n, ¬ (p : ℤ) ∣ (P ^ n).coeff 0) ∧
      ((∃ n, (p : ℤ) ∣ (P ^ n).coeff 0) →
        ({n : ℕ | F (fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod p)) = F 0} :
          Set ℕ).HasDensity 1) := by
  let F' : (Fin ℓ → ZMod (p ^ 1)) → X := fun v => F (fun i => (v i).cast)
  have hcast : ∀ n, F' (fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod (p ^ 1))) =
      F (fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod p)) := fun n => by
    dsimp [F']
    congr 1
    funext i
    simp
  have h0 : F' 0 = F 0 := by
    dsimp [F']
    congr 1
    funext i
    simp
  have h := combination_mod_primePow_aux (a := 1) hp Nat.one_pos P F' k Q (by
    obtain ⟨n, hn⟩ := hb
    exact ⟨n, by rwa [hcast n, h0]⟩)
  simpa only [hcast, h0] using h

/-! ### Section 5: prime powers -/


/-- **Linear recurrence of constant terms modulo $p^a$.** Let $p$ be a prime, let $a \ge 1$, and
let $P, Q$ be Laurent polynomials with integer coefficients in $r$ variables; write
$\operatorname{ct}[f]$ for the constant term of $f$. Suppose $p^a \nmid \operatorname{ct}[P^n Q]$
for some $n \in \mathbb{N}$. Then the sequence $u_n = \operatorname{ct}[P^n Q] \bmod p^a$ is
linearly recurrent if and only if $p \nmid \operatorname{ct}[P^n]$ for all $n \in \mathbb{N}$, and
if $u$ is not linearly recurrent, then the set of $n$ with $p^a \mid \operatorname{ct}[P^n Q]$ has
natural density $1$.

In particular, as long as $u$ is not identically $0$, whether it is linearly recurrent does not
depend on $Q$ or $a$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Theorem 33 (`jis-2026-26.4.2-thm-33`). -/
public theorem isLinearlyRecurrentSeq_constantTerm_mod_primePow_iff {r p a : ℕ}
    (hp : p.Prime) (ha : 0 < a) (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hQ : ∃ n, ¬ (p : ℤ) ^ a ∣ (P ^ n * Q).coeff 0) :
    (IsLinearlyRecurrentSeq (fun n => ((P ^ n * Q).coeff 0 : ZMod (p ^ a))) ↔
        ∀ n, ¬ (p : ℤ) ∣ (P ^ n).coeff 0) ∧
      (¬ IsLinearlyRecurrentSeq (fun n => ((P ^ n * Q).coeff 0 : ZMod (p ^ a))) →
        ({n : ℕ | (p : ℤ) ^ a ∣ (P ^ n * Q).coeff 0} : Set ℕ).HasDensity 1) := by
  have h := combination_mod_primePow_aux (ℓ := 1) hp ha P
    (fun v : Fin 1 → ZMod (p ^ a) => v 0) (fun _ => 0) (fun _ => Q) (by
      obtain ⟨n, hn⟩ := hQ
      refine ⟨n, ?_⟩
      simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hn)
  have hseq : (fun n => ((P ^ (n + 0) * Q).coeff 0 : ZMod (p ^ a))) =
      (fun n => ((P ^ n * Q).coeff 0 : ZMod (p ^ a))) := by
    funext n
    simp
  rw [hseq] at h
  refine ⟨h.1, fun hnot => ?_⟩
  have hex : ∃ n, (p : ℤ) ∣ (P ^ n).coeff 0 := by
    by_contra hall
    push Not at hall
    exact hnot (h.1.mpr hall)
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h.2 hex

/-- **Linear recurrence of combinations of constant terms modulo $p^a$.** Let $p$ be a prime,
let $a \ge 1$, let $P, Q_1, \dots, Q_\ell$ be Laurent polynomials with integer coefficients in
$r$ variables, let $k_1, \dots, k_\ell \in \mathbb{N}$, and let
$F \colon (\mathbb{Z}/p^a\mathbb{Z})^\ell \to X$ be a map to a set $X$. Write
$\operatorname{ct}[f]$ for the constant term of $f$ and, for $n \in \mathbb{N}$, let
$b_n = F(\operatorname{ct}[P^{n+k_1} Q_1] \bmod p^a, \dots,
\operatorname{ct}[P^{n+k_\ell} Q_\ell] \bmod p^a)$. Suppose $b_n \ne F(0, \dots, 0)$ for some $n$.
Then $(b_n)$ is linearly recurrent if and only if $p \nmid \operatorname{ct}[P^n]$ for all
$n \in \mathbb{N}$, and if $p \mid \operatorname{ct}[P^n]$ for some $n$, then the set of $n$ with
$b_n = F(0, \dots, 0)$ has natural density $1$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Corollary 34 (`jis-2026-26.4.2-cor-34`). -/
public theorem isLinearlyRecurrentSeq_combination_mod_primePow_iff {r p a ℓ : ℕ}
    {X : Type*} (hp : p.Prime) (ha : 0 < a) (P : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (F : (Fin ℓ → ZMod (p ^ a)) → X) (k : Fin ℓ → ℕ)
    (Q : Fin ℓ → AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hb : ∃ n, F (fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod (p ^ a))) ≠ F 0) :
    (IsLinearlyRecurrentSeq
        (fun n => F fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod (p ^ a))) ↔
        ∀ n, ¬ (p : ℤ) ∣ (P ^ n).coeff 0) ∧
      ((∃ n, (p : ℤ) ∣ (P ^ n).coeff 0) →
        ({n : ℕ | F (fun i => ((P ^ (n + k i) * Q i).coeff 0 : ZMod (p ^ a))) = F 0} :
          Set ℕ).HasDensity 1) :=
  combination_mod_primePow_aux hp ha P F k Q hb

end

end MetaMathlibExt
