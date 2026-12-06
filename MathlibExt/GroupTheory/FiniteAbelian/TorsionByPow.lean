/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Torsion of a finite abelian group with prescribed counts

If `H` is a finite abelian group and the `m`-torsion subgroup `H[m]` has `m ^ r` elements for
every positive divisor `m` of `n ≥ 1`, then `H[n] ≃+ (ZMod n) ^ r`
(J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Chapter I, Remark 7.3, p. 34).

The proof is by induction on `r`, for a finite abelian group `K` killed by `n`. When `r ≥ 1`,
the counts force the exponent of `K` to be `n`, so `K` has an element `x` of order `n`. The
embedding of `ZMod n` sending `1` to `x` splits: the character `k ↦ k / n` of `ZMod n` into
`ℚ/ℤ` extends to `K`, and its kernel `D` is a complement, so `K ≃+ ZMod n × D`. Counting
torsion in the product shows that `D` has the counts for `r - 1`.
-/

open Function

-- The homomorphism `ZMod n →+ G` sending `1` to an element `y` with `n • y = 0`.
private noncomputable def zmodHomOf {n : ℕ} {G : Type*} [AddCommGroup G] (y : G)
    (hy : n • y = 0) : ZMod n →+ G :=
  ZMod.lift n ⟨zmultiplesHom G y, by simpa [natCast_zsmul] using hy⟩

private lemma zmodHomOf_intCast {n : ℕ} {G : Type*} [AddCommGroup G] (y : G)
    (hy : n • y = 0) (j : ℤ) : zmodHomOf y hy (j : ZMod n) = j • y := by
  simp [zmodHomOf, ZMod.lift_coe]

-- An element of order exactly `n` gives an injective homomorphism from `ZMod n`.
private lemma zmodHomOf_injective {n : ℕ} {G : Type*} [AddCommGroup G] (y : G)
    (hy0 : n • y = 0) (hy : addOrderOf y = n) : Injective (zmodHomOf y hy0) := by
  rw [injective_iff_map_eq_zero]
  intro k hk
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
  rw [zmodHomOf_intCast] at hk
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hy]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk

-- The class of `1 / n` in `ℚ/ℤ` is killed by `n`.
private lemma nsmul_coe_one_div_eq_zero {n : ℕ} (hn : n ≠ 0) :
    n • ((((1 : ℚ) / n : ℚ)) : AddCircle (1 : ℚ)) = 0 := by
  rw [← AddCircle.coe_nsmul (p := (1 : ℚ)), nsmul_eq_mul,
    mul_one_div_cancel (by exact_mod_cast hn)]
  exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨1, one_smul _ _⟩

-- Every element of `ℚ/ℤ` killed by `n` is a multiple of the class of `1 / n`.
private lemma exists_zsmul_coe_one_div_eq {n : ℕ} (hn : n ≠ 0) (t : AddCircle (1 : ℚ))
    (ht : n • t = 0) : ∃ j : ℤ, j • ((((1 : ℚ) / n : ℚ)) : AddCircle (1 : ℚ)) = t := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective t
  have h : ((n • q : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_nsmul]
    exact ht
  obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp h
  refine ⟨j, ?_⟩
  rw [← AddCircle.coe_zsmul (p := (1 : ℚ))]
  congr 1
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at hj ⊢
  rw [hj]
  field_simp

-- In an abelian group killed by `n ≠ 0`, the cyclic subgroup of an element of order `n` has a
-- complement.
private lemma exists_zmod_prod_addEquiv {n : ℕ} {K : Type*} [AddCommGroup K] (hn : n ≠ 0)
    (hK : ∀ y : K, n • y = 0) (x : K) (hx : addOrderOf x = n) :
    ∃ D : AddSubgroup K, Nonempty ((ZMod n × D) ≃+ K) := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  set c : AddCircle (1 : ℚ) := (((1 : ℚ) / n : ℚ) : AddCircle (1 : ℚ))
  have hc0 : n • c = 0 := nsmul_coe_one_div_eq_zero hn
  have hc : addOrderOf c = n := AddCircle.addOrderOf_period_div (Nat.pos_of_ne_zero hn)
  set ι := zmodHomOf x (hK x)
  set ψ := zmodHomOf c hc0
  have hι : Injective ι := zmodHomOf_injective x (hK x) hx
  have hψ : Injective ψ := zmodHomOf_injective c hc0 hc
  -- Extend `ψ` along `ι` to a character `χ` of `K`.
  obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective ι.toIntLinearMap hι
    (ψ : CharacterModule (ZMod n))
  let χ' : K →+ AddCircle (1 : ℚ) := χ
  have hχι : ∀ k, χ' (ι k) = ψ k := fun k => by
    have := DFunLike.congr_fun hχ k
    rwa [CharacterModule.dual_apply] at this
  refine ⟨χ'.ker, ⟨AddEquiv.ofBijective (ι.coprod χ'.ker.subtype) ⟨?_, ?_⟩⟩⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨k, d⟩ h
    simp only [AddMonoidHom.coprod_apply, AddSubgroup.coe_subtype] at h
    have hk : ψ k = 0 := by
      have h' := congrArg χ' h
      rw [map_add, map_zero, (AddMonoidHom.mem_ker).mp d.2, add_zero, hχι] at h'
      exact h'
    have hk0 : k = 0 := hψ (by rw [hk, map_zero])
    subst hk0
    simp only [map_zero, zero_add] at h
    ext
    · rfl
    · exact h
  · intro y
    have hy : n • χ' y = 0 := by rw [← map_nsmul, hK, map_zero]
    obtain ⟨j, hj⟩ := exists_zsmul_coe_one_div_eq hn _ hy
    have hψj : ψ (j : ZMod n) = χ' y := by
      rw [zmodHomOf_intCast]
      exact hj
    refine ⟨((j : ZMod n), ⟨y - ι j, ?_⟩), ?_⟩
    · rw [AddMonoidHom.mem_ker, map_sub, hχι, hψj, sub_self]
    · simp

-- The number of elements killed by `m` is invariant under additive equivalences.
private lemma card_nsmul_eq_zero_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (m : ℕ) : Nat.card {a : A // m • a = 0} = Nat.card {b : B // m • b = 0} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun a => ⟨fun h => by
    change m • e a = 0
    rw [← map_nsmul, h, map_zero], fun h => by
    apply e.injective
    rw [map_nsmul, map_zero]
    exact h⟩)

-- The number of elements killed by `m` is multiplicative in products.
private lemma card_nsmul_eq_zero_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) : Nat.card {p : A × B // m • p = 0} =
      Nat.card {a : A // m • a = 0} * Nat.card {b : B // m • b = 0} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

-- `ZMod n` has exactly `m` elements killed by a divisor `m` of `n`.
private lemma card_zmod_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0) {m : ℕ} (hm : 0 < m)
    (hmn : m ∣ n) : Nat.card {k : ZMod n // m • k = 0} = m := by
  classical
  have : NeZero n := ⟨hn⟩
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsAddCyclic.card_nsmul_eq_zero_le hm
  · set a : ZMod n := ((n / m : ℕ) : ZMod n) with hadef
    have ha : addOrderOf a = m := by
      rw [hadef, ZMod.addOrderOf_coe _ hn, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hmn),
        Nat.div_div_self hmn hn]
    have hsub : ∀ k ∈ AddSubgroup.zmultiples a, m • k = 0 := by
      rintro _ ⟨j, rfl⟩
      rw [← natCast_zsmul, smul_smul, mul_comm, ← smul_smul, natCast_zsmul, ← ha,
        addOrderOf_nsmul_eq_zero, smul_zero]
    calc m = Nat.card (AddSubgroup.zmultiples a) := by rw [Nat.card_zmultiples, ha]
      _ ≤ _ := Nat.card_le_card_of_injective (fun k => ⟨k.1, hsub k.1 k.2⟩)
          (fun k l h => by
            simp only [Subtype.mk.injEq] at h
            exact Subtype.ext h)

-- The statement for a finite abelian group killed by `n`, by induction on `r`.
private lemma nonempty_pi_zmod_addEquiv_of_card_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0) :
    ∀ (r : ℕ) (K : Type*) [AddCommGroup K] [Finite K], (∀ y : K, n • y = 0) →
      (∀ m : ℕ, 0 < m → m ∣ n → Nat.card {y : K // m • y = 0} = m ^ r) →
      Nonempty ((Fin r → ZMod n) ≃+ K) := by
  intro r
  induction r with
  | zero =>
    intro K _ _ hK hcard
    have h1 := hcard n (Nat.pos_of_ne_zero hn) dvd_rfl
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hK), pow_zero] at h1
    have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp h1).1
    exact ⟨AddEquiv.ofBijective (0 : (Fin 0 → ZMod n) →+ K)
      ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  | succ r ih =>
    intro K _ _ hK hcard
    -- Comparing `|K[e]|` with `|K[n]|` shows that the exponent `e` of `K` is `n`.
    have hexp : AddMonoid.exponent K = n := by
      have he : AddMonoid.exponent K ∣ n := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hK
      have hepos : 0 < AddMonoid.exponent K :=
        Nat.pos_of_dvd_of_pos he (Nat.pos_of_ne_zero hn)
      have h1 := hcard _ hepos he
      have h2 := hcard n (Nat.pos_of_ne_zero hn) dvd_rfl
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv AddMonoid.exponent_nsmul_eq_zero)] at h1
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hK), h1] at h2
      exact Nat.pow_left_injective (Nat.succ_ne_zero r) h2
    obtain ⟨x, hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent
      (AddMonoid.ExponentExists.of_finite (G := K))
    obtain ⟨D, ⟨φ⟩⟩ := exists_zmod_prod_addEquiv hn hK x (hx.trans hexp)
    have hD : ∀ m : ℕ, 0 < m → m ∣ n → Nat.card {y : D // m • y = 0} = m ^ r := by
      intro m hm hmn
      have h := hcard m hm hmn
      rw [← card_nsmul_eq_zero_congr φ, card_nsmul_eq_zero_prod,
        card_zmod_nsmul_eq_zero hn hm hmn] at h
      exact Nat.eq_of_mul_eq_mul_left hm (h.trans (pow_succ' m r))
    obtain ⟨ψ⟩ := ih D (fun y => Subtype.ext (by simp [hK])) hD
    exact ⟨((Fin.consLinearEquiv ℤ fun _ : Fin (r + 1) => ZMod n).symm.toAddEquiv.trans
      ((AddEquiv.refl (ZMod n)).prodCongr ψ)).trans φ⟩

-- For `m ∣ n`, the elements of `H[n]` killed by `m` are the elements of `H[m]`.
private def torsionBy_nsmul_eq_zero_equiv {H : Type*} [AddCommGroup H] {m n : ℕ}
    (hmn : m ∣ n) :
    {y : Submodule.torsionBy ℤ H (n : ℤ) // m • y = 0} ≃ Submodule.torsionBy ℤ H (m : ℤ) where
  toFun y := ⟨y.1.1, by
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
    simpa using congrArg Subtype.val y.2⟩
  invFun z := ⟨⟨z.1, by
    obtain ⟨c, rfl⟩ := hmn
    have hz : (m : ℤ) • (z : H) = 0 := (Submodule.mem_torsionBy_iff _ _).mp z.2
    rw [Submodule.mem_torsionBy_iff, Nat.cast_mul, mul_comm, mul_smul, hz, smul_zero]⟩, by
    have hz : (m : ℤ) • (z : H) = 0 := (Submodule.mem_torsionBy_iff _ _).mp z.2
    apply Subtype.ext
    change m • (z : H) = (0 : H)
    rw [← natCast_zsmul]
    exact hz⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace AddCommGroup

/-- **Torsion of a finite abelian group with prescribed counts.** Let $n \ge 1$ and $r \ge 0$ be
integers and $H$ a finite abelian group such that the subgroup
$H[m] = \{h \in H : m h = 0\}$ has order $m^r$ for every positive divisor $m$ of $n$. Then
$H[n] \cong (\mathbb{Z}/n\mathbb{Z})^r$; that is, $H[n]$ is a free $\mathbb{Z}/n\mathbb{Z}$-module
of rank $r$, as every additive isomorphism between $\mathbb{Z}/n\mathbb{Z}$-modules is
$\mathbb{Z}/n\mathbb{Z}$-linear. Here $H[m]$ is `Submodule.torsionBy ℤ H m`, orders are counted
with `Nat.card`, and the isomorphism is an additive equivalence from `Fin r → ZMod n`. -/
public theorem nonempty_pi_zmod_addEquiv_torsionBy_of_card_torsionBy_eq_pow
    {H : Type*} [AddCommGroup H] [Finite H] {n r : ℕ} (hn : 0 < n)
    (hcard : ∀ m : ℕ, 0 < m → m ∣ n →
      Nat.card (Submodule.torsionBy ℤ H (m : ℤ)) = m ^ r) :
    Nonempty ((Fin r → ZMod n) ≃+ Submodule.torsionBy ℤ H (n : ℤ)) := by
  refine nonempty_pi_zmod_addEquiv_of_card_nsmul_eq_zero hn.ne' r _ (fun y => ?_)
    (fun m hm hmn => ?_)
  · apply Subtype.ext
    change n • (y : H) = (0 : H)
    rw [← natCast_zsmul]
    exact (Submodule.mem_torsionBy_iff _ _).mp y.2
  · rw [← hcard m hm hmn]
    exact Nat.card_congr (torsionBy_nsmul_eq_zero_equiv hmn)

end AddCommGroup
