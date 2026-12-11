/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

UnsolvedMath record UM-00700119 (`KOU-2.46`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
Adapted portions: the definitions `IsVirtuallyResiduallyFiniteP` and
`charZeroLinearVirtuallyResiduallyP` and their docstrings, moved verbatim from
`WantedExt/GroupTheory/LinearGroupVirtuallyResiduallyPKourovka2Problem46Wanted.lean`.
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import MathlibExt.GroupTheory.ResiduallyFiniteP
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.Spectrum.Prime.Chevalley


/-!
# Characteristic-zero linear groups virtually residually finite `p`

Defines `IsVirtuallyResiduallyFiniteP` and `charZeroLinearVirtuallyResiduallyP`, and proves
`charZeroLinearVirtuallyResiduallyP_holds`. A finite-type ℤ-algebra that is a characteristic-zero
domain has a maximal ideal containing `p` for every sufficiently large prime `p`, and every residue
field of a finite-type ℤ-algebra in characteristic `p` is finite. Kernels of reduction have finite
index; reduction modulo ideal powers separates their elements into finite `p`-groups.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v48 (2026), Archive of Solved Problems, Problem 2.46 (Yu. I.
Merzlyakov).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LinearGroupVirtuallyResiduallyPKourovka2Problem46Wanted

open MathlibExt.GroupTheory.KourovkaNotebookShared (IsResiduallyFiniteP)

/-- The matrix group `G ≤ GLₙ(K)` has a subgroup of finite index that is residually a finite
`p`-group (`IsResiduallyFiniteP`; both statements below apply it for prime `p` only). -/
def IsVirtuallyResiduallyFiniteP (p : ℕ) {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsResiduallyFiniteP p H

/-- Kourovka 2.46 (Yu. I. Merzlyakov), characteristic zero: a finitely generated matrix group over
a field of characteristic `0` has, for all but finitely many primes `p`, a subgroup of finite
index that is residually a finite `p`-group. -/
def charZeroLinearVirtuallyResiduallyP : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)), Group.FG G →
    ∀ᶠ p in Filter.atTop, p.Prime → IsVirtuallyResiduallyFiniteP p G

private theorem large_primes (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → ∃ m : Ideal R,
      m.IsMaximal ∧ (p : R) ∈ m := by
  have : Module.Flat ℤ R := inferInstance
  have : Algebra.HasGoingDown ℤ R := Algebra.HasGoingDown.of_flat (R := ℤ) (S := R)
  have : Algebra.FinitePresentation ℤ R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let x : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  let z : PrimeSpectrum ℤ := ⟨⊥, inferInstance⟩
  have hx : PrimeSpectrum.comap (algebraMap ℤ R) x = z := by
    apply PrimeSpectrum.ext
    change RingHom.ker (algebraMap ℤ R) = ⊥
    exact (RingHom.injective_iff_ker_eq_bot _).mp (RingHom.injective_int _)
  have hopen : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap ℤ R))) := by
    simpa only [Set.image_univ] using
      PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := ℤ) (S := R) Set.univ isOpen_univ
  have hz : z ∈ Set.range (PrimeSpectrum.comap (algebraMap ℤ R)) := ⟨x, hx⟩
  obtain ⟨U, hU, hzU, hUsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.mem_nhds_iff.mp (hopen.mem_nhds hz)
  obtain ⟨V, ⟨a, rfl⟩, rfl⟩ := hU
  have ha : a ≠ 0 := by simpa [z] using hzU
  refine ⟨a.natAbs + 1, fun p hp hprime => ?_⟩
  have hnotdvd : ¬ (p : ℤ) ∣ a := by
    intro h
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp h)
    omega
  have hmax : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hprime).irreducible
  let y : PrimeSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, hmax.isPrime⟩
  have hy : y ∈ PrimeSpectrum.basicOpen a := by
    change a ∉ Ideal.span {(p : ℤ)}
    simpa only [Ideal.mem_span_singleton] using hnotdvd
  obtain ⟨q, hq⟩ := hUsub hy
  obtain ⟨m, hm, hqm⟩ := q.asIdeal.exists_le_maximal q.isPrime.ne_top
  refine ⟨m, hm, hqm ?_⟩
  have hpeq : q.asIdeal.comap (algebraMap ℤ R) = y.asIdeal :=
    congrArg PrimeSpectrum.asIdeal hq
  have hpq : (p : ℤ) ∈ q.asIdeal.comap (algebraMap ℤ R) := by
    rw [hpeq]
    exact Ideal.mem_span_singleton_self _
  change algebraMap ℤ R (p : ℤ) ∈ q.asIdeal at hpq
  simpa only [map_natCast] using hpq

private theorem finite_residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (p : ℕ) (hp : p.Prime) (m : Ideal R) (hm : m.IsMaximal)
    (hpm : (p : R) ∈ m) : Finite (R ⧸ m) := by
  have : m.IsMaximal := hm
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have : CharP (R ⧸ m) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk m)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpm)
  let _ := ZMod.algebra (R ⧸ m) p
  have hcomp : (algebraMap (ZMod p) (R ⧸ m)).comp (algebraMap ℤ (ZMod p)) =
      algebraMap ℤ (R ⧸ m) := Subsingleton.elim _ _
  have : Algebra.FiniteType (ZMod p) (R ⧸ m) :=
    RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType
      (hcomp.symm ▸ RingHom.finiteType_algebraMap.mpr inferInstance))
  have : Fact p.Prime := ⟨hp⟩
  have : Module.Finite (ZMod p) (R ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing (ZMod p) (R ⧸ m)
  exact Module.finite_of_finite (ZMod p)

open scoped Pointwise in
private theorem coefficient_ring {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (hFG : Group.FG G) :
    ∃ B : Subalgebra ℤ K, Algebra.FiniteType ℤ B ∧
      ∃ φ : G →* Matrix.GeneralLinearGroup (Fin n) B, Function.Injective φ := by
  classical
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp hFG
  let E : G → Matrix (Fin n) (Fin n) K := fun g => (g : Matrix.GeneralLinearGroup (Fin n) K)
  let T : Finset K := (S ∪ S⁻¹).biUnion fun s => Finset.univ.biUnion fun i =>
    Finset.univ.image fun j => E s i j
  let B : Subalgebra ℤ K := Algebra.adjoin ℤ (T : Set K)
  have hgen : ∀ s ∈ S ∪ S⁻¹, ∀ i j, E s i j ∈ B := by
    intro s hs i j
    apply Algebra.subset_adjoin
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩
  have hentries : ∀ g : G, (∀ i j, E g i j ∈ B) ∧ (∀ i j, E g⁻¹ i j ∈ B) := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top _
    refine Subgroup.closure_induction (p := fun g _ =>
      (∀ i j, E g i j ∈ B) ∧ (∀ i j, E g⁻¹ i j ∈ B)) ?_ ?_ ?_ ?_ hg
    · intro s hs
      exact ⟨hgen s (Finset.mem_union_left _ hs),
        hgen s⁻¹ (Finset.mem_union_right _ (by simpa))⟩
    · constructor <;> intro i j <;> simp only [inv_one, E, Subgroup.coe_one,
        Units.val_one, Matrix.one_apply] <;> split_ifs <;> simp
    · intro a b ha hb h₁ h₂
      constructor
      · intro i j
        simpa only [E, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply] using
          B.sum_mem (fun l _ => B.mul_mem (h₁.1 i l) (h₂.1 l j))
      · intro i j
        simpa only [mul_inv_rev, E, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply] using
          B.sum_mem (fun l _ => B.mul_mem (h₂.2 i l) (h₁.2 l j))
    · intro a ha h
      exact ⟨h.2, by simpa only [inv_inv] using h.1⟩
  let M : G → Matrix (Fin n) (Fin n) B := fun g i j => ⟨E g i j, hentries g |>.1 i j⟩
  have hMone : M 1 = 1 := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    simp only [M, E, Subgroup.coe_one, Units.val_one, Matrix.one_apply]
    split_ifs <;> rfl
  have hMmul : ∀ a b, M (a * b) = M a * M b := by
    intro a b
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    change E (a * b) i j = B.val ((M a * M b) i j)
    rw [Matrix.mul_apply, map_sum]
    simp only [map_mul]
    simp [M, E, Matrix.mul_apply]
  let φ : G →* Matrix.GeneralLinearGroup (Fin n) B :=
    { toFun := fun g => ⟨M g, M g⁻¹, by rw [← hMmul, mul_inv_cancel, hMone],
        by rw [← hMmul, inv_mul_cancel, hMone]⟩
      map_one' := Units.ext hMone
      map_mul' := fun a b => Units.ext (hMmul a b) }
  refine ⟨B, Algebra.FiniteType.adjoin_of_finite T.finite_toSet, φ, ?_⟩
  intro a b h
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact congrArg Subtype.val (congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin n) B => (g : Matrix (Fin n) (Fin n) B) i j) h)

private theorem pow_entries_mem {R : Type*} [CommRing R] {n : Type*}
    [Fintype n] [DecidableEq n] (I : Ideal R) (A : Matrix n n R)
    (hA : ∀ i j, A i j ∈ I) (k : ℕ) : ∀ i j, (A ^ k) i j ∈ I ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih i l) (hA l j)

private theorem congruence_step {R : Type*} [CommRing R] {n : Type*}
    [Fintype n] [DecidableEq n] (I : Ideal R) (p : ℕ)
    (hIp : (p : R) ∈ I) (A : Matrix n n R) (k : ℕ)
    (hA : ∀ i j, (A - 1) i j ∈ I ^ (k + 1)) :
    ∀ i j, (A ^ p - 1) i j ∈ I ^ (k + 2) := by
  let B := A - 1
  have hAB : A = B + 1 := by dsimp [B]; simp
  rw [hAB, (Commute.one_right B).add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right]
  intro i j
  rw [Matrix.sum_apply]
  apply Ideal.sum_mem
  intro m hm
  by_cases hm0 : m = 0
  · subst m
    simp only [zero_add, pow_one, Nat.choose_one_right]
    rw [← Matrix.diagonal_natCast, Matrix.mul_diagonal]
    simpa [B, mul_comm, pow_succ'] using Ideal.mul_mem_mul hIp (hA i j)
  · have hmem := pow_entries_mem (I ^ (k + 1)) B hA (m + 1) i j
    rw [← pow_mul] at hmem
    have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hle : k + 2 ≤ (k + 1) * (m + 1) := by nlinarith
    have hdeep := Ideal.pow_le_pow_right hle hmem
    rw [← Matrix.diagonal_natCast, Matrix.mul_diagonal]
    exact Ideal.mul_mem_right _ _ hdeep

private theorem congruence_iter {R : Type*} [CommRing R] {n : Type*}
    [Fintype n] [DecidableEq n] (I : Ideal R) (p : ℕ) (hIp : (p : R) ∈ I)
    (A : Matrix n n R) (hA : ∀ i j, (A - 1) i j ∈ I) (k : ℕ) :
    ∀ i j, (A ^ p ^ k - 1) i j ∈ I ^ (k + 1) := by
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    simpa only [pow_succ p, pow_mul, Nat.add_assoc] using
      congruence_step I p hIp (A ^ p ^ k) k ih

private theorem congruence_kernel {R G : Type*} [CommRing R] [IsNoetherianRing R]
    [IsDomain R] [Group G]
    {n : ℕ} (p : ℕ) (hp : p.Prime) (m : Ideal R) (hm : m.IsMaximal)
    [Finite (R ⧸ m)] (hpm : (p : R) ∈ m)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) (hρ : Function.Injective ρ) :
    let H := ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m)).comp ρ).ker
    H.FiniteIndex ∧ IsResiduallyFiniteP p H := by
  classical
  let H := ((Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m)).comp ρ).ker
  refine ⟨Subgroup.finiteIndex_ker _, ?_⟩
  intro g hg
  have hne : (ρ (g : G) : Matrix (Fin n) (Fin n) R) ≠ 1 := by
    intro h
    apply hg
    apply Subtype.ext
    apply hρ
    exact (Units.ext h).trans ρ.map_one.symm
  obtain ⟨i, j, hij⟩ : ∃ i j,
      ((ρ (g : G) : Matrix (Fin n) (Fin n) R) - 1) i j ≠ 0 := by
    by_contra! h
    apply hne
    ext i j
    exact sub_eq_zero.mp (h i j)
  obtain ⟨k, hk⟩ :
      ∃ k, ((ρ (g : G) : Matrix (Fin n) (Fin n) R) - 1) i j ∉ m ^ k := by
    by_contra! h
    apply hij
    have hmem : ((ρ (g : G) : Matrix (Fin n) (Fin n) R) - 1) i j ∈
        ⨅ k : ℕ, m ^ k := (Submodule.mem_iInf (fun k : ℕ => m ^ k)).mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain m hm.ne_top] at hmem
    exact hmem
  have : Finite (R ⧸ m ^ k) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) k
  let ψ : H →* Matrix.GeneralLinearGroup (Fin n) (R ⧸ m ^ k) :=
    (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m ^ k))).comp (ρ.comp H.subtype)
  refine ⟨ψ.ker, ψ.normal_ker, ?_, ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    rw [Subgroup.index_ker]
    apply IsPGroup.iff_card.mp
    rintro ⟨_, x, rfl⟩
    refine ⟨k, Subtype.ext ?_⟩
    have hx : ∀ i j, ((ρ (x : G) : Matrix (Fin n) (Fin n) R) - 1) i j ∈ m := by
      have h := x.property
      change Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m) (ρ (x : G)) = 1 at h
      intro i j
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have he := congrArg (fun A : Matrix.GeneralLinearGroup (Fin n) (R ⧸ m) =>
        (A : Matrix (Fin n) (Fin n) (R ⧸ m)) i j) h
      by_cases hic : i = j <;>
        simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply, hic, map_sub,
          sub_eq_zero] using he
    change Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (m ^ k))
      (ρ (x : G)) ^ p ^ k = 1
    rw [← map_pow]
    have hpow := congruence_iter m p hpm (ρ (x : G) : Matrix (Fin n) (Fin n) R) hx k
    apply Units.ext
    ext a b
    have hmem := Ideal.pow_le_pow_right (Nat.le_succ k) (hpow a b)
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    by_cases hab : a = b <;>
      simpa [Matrix.GeneralLinearGroup.map_apply, Units.val_pow_eq_pow_val,
        ← Matrix.map_pow, Matrix.one_apply, hab, map_sub, sub_eq_zero] using hz
  · intro hmem
    apply hk
    have h : ψ g = 1 := hmem
    have he := congrArg (fun A : Matrix.GeneralLinearGroup (Fin n) (R ⧸ m ^ k) =>
      (A : Matrix (Fin n) (Fin n) (R ⧸ m ^ k)) i j) h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    by_cases hic : i = j <;>
      simpa [ψ, Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply, hic, map_sub,
        sub_eq_zero] using he

/-- **Finitely generated linear groups in characteristic zero are virtually residually p for almost
all p.** Let $K$ be a field of characteristic $0$ and $G$ a finitely generated subgroup of
$\mathrm{GL}_n(K)$. Then for all but finitely many primes $p$, $G$ has a subgroup of finite index
(depending on $p$) that is residually a finite $p$-group. A group $H$ is residually a finite
$p$-group if every element $h \ne 1$ lies outside some normal subgroup of $H$ of index $p^k$ for
some $k \ge 0$. This is the characteristic-zero part of the answer to Kourovka Problem 2.46: no
extra condition is needed.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v48 (2026), Archive of Solved Problems, Problem 2.46 (Yu. I.
Merzlyakov). Characteristic-zero resolution: M. I. Kargapolov, Algebra i Logika 6 (1967), no. 5,
17-20; Yu. I. Merzlyakov, Soviet Math. Dokl. 8 (1967), 1538-1541; V. P. Platonov, Dokl. Akad. Nauk
Belarus. SSR 12 (1968), no. 6, 492-494, as recorded in the Kourovka Notebook's Archive of Solved
Problems (21st issue, arXiv:1401.0300v48). -/
public theorem charZeroLinearVirtuallyResiduallyP_holds : charZeroLinearVirtuallyResiduallyP := by
  intro K _ _ n G hFG
  obtain ⟨B, hB, ρ, hρ⟩ := coefficient_ring G hFG
  have : Algebra.FiniteType ℤ B := hB
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  obtain ⟨N, hN⟩ := large_primes B
  refine Filter.eventually_atTop.mpr ⟨N, fun p hp hprime => ?_⟩
  obtain ⟨m, hm, hpm⟩ := hN p hp hprime
  have : Finite (B ⧸ m) := finite_residue B p hprime m hm hpm
  exact ⟨_, congruence_kernel p hprime m hm hpm ρ hρ⟩

end MathlibExt.GroupTheory.LinearGroupVirtuallyResiduallyPKourovka2Problem46Wanted
