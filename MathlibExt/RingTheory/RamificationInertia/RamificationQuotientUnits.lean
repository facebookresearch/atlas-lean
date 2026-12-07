/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.PrincipalUnitsQuotient
public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotients

/-!
# Embeddings of the ramification quotients into the unit filtration

Let `B` be a discrete valuation ring with maximal ideal `𝔪_B`, let a group `G` act on `B` by ring
automorphisms, let `G_i = Ideal.ramificationGroup G 𝔪_B i` be the lower ramification groups, and
let `U^i = IsLocalRing.principalUnits B i` (so `U^0 = Bˣ` and `U^i = 1 + 𝔪_B ^ i`). For a
uniformizer `ϖ`, this file builds, for every `n : ℕ` at once, the homomorphism
`θ_n : G_n / G_{n+1} → U^n / U^{n+1}` sending the class of `σ` to the class of `σ(ϖ)/ϖ`, as in
J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface
dated May 24, 2022), §1.3.1, p. 23, Proposition 1.64, the map `(1.34)`. It does not depend on the
uniformizer, and it is injective when `ϖ` generates `B` as an algebra over a ring on which `G_0`
acts trivially (the generator hypothesis of
`Ideal.mem_ramificationGroup_iff_uniformizerRatio_sub_one_mem`, Fontaine–Ouyang,
Proposition 1.62 and its proof, p. 22).

Composed with the isomorphisms of
`MathlibExt.RingTheory.DiscreteValuationRing.PrincipalUnitsQuotient` (Fontaine–Ouyang,
Proposition 1.63), `θ_n` becomes `Ideal.ramificationQuotientZeroHom` for
`n = 0` and `Ideal.ramificationQuotientHom` for `n ≥ 1`.

## Main results

* `Ideal.uniformizerRatio_mem_principalUnits`: `σ(ϖ)/ϖ ∈ U^n` for `σ ∈ G_n`, the map
  `G_n → U^n` of Proposition 1.64.
* `Ideal.ramificationGroupUnitsHom` and `Ideal.ramificationQuotientUnitsHom`: the maps
  `G_n → U^n / U^{n+1}` and `θ_n : G_n / G_{n+1} → U^n / U^{n+1}`, for every `n ≥ 0`.
* `Ideal.ramificationGroupUnitsHom_eq`: independence of the uniformizer.
* `Ideal.ker_ramificationGroupUnitsHom` and `Ideal.ramificationQuotientUnitsHom_injective`: the
  kernel is `G_{n+1}`, and `θ_n` is injective, under the generator hypothesis.
* `Ideal.principalUnitsQuotientEquiv_ramificationQuotientUnitsHom` and
  `Ideal.unitsQuotientPrincipalUnitsOneEquiv_map_ramificationQuotientUnitsHom`: the compatibility
  with `Ideal.ramificationQuotientHom` and `Ideal.ramificationQuotientZeroHom`.
-/

@[expose] public section

open IsLocalRing
open IsDiscreteValuationRing (principalUnitsQuotientEquiv uniformizerRatio
  uniformizerRatio_sub_one_mem_iff val_uniformizerRatio_mul)

namespace IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- **Equality in $U^n / U^{n+1}$.** Let $R$ be a local ring with maximal ideal $\mathfrak{m}$
and principal units $U^i = 1 + \mathfrak{m}^i$ (with $U^0 = R^\times$). Two elements $u, v$ of
$U^n$ have the same class in $U^n / U^{n+1}$ if and only if
$u - v \in \mathfrak{m}^{n+1}$. -/
theorem principalUnits_mk_eq_mk_iff {n : ℕ} (u v : principalUnits R n) :
    (u : principalUnits R n ⧸ (principalUnits R (n + 1)).subgroupOf (principalUnits R n)) = v ↔
      ((u : Rˣ) : R) - ((v : Rˣ) : R) ∈ maximalIdeal R ^ (n + 1) := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_principalUnits_iff]
  have h : (((u⁻¹ * v : principalUnits R n) : Rˣ) : R) - 1 =
      (((u : Rˣ)⁻¹ : Rˣ) : R) * -(((u : Rˣ) : R) - ((v : Rˣ) : R)) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rw [mul_neg, mul_sub, Units.inv_mul, neg_sub]
  rw [h, Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _), neg_mem_iff]

end IsLocalRing

namespace Ideal

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  {G : Type*} [Group G] [MulSemiringAction G B] {ϖ : B}

/-- **$\sigma(\varpi)/\varpi$ lies in $U^n$.** Let $B$ be a discrete valuation ring with
uniformizer $\varpi$ and maximal ideal $\mathfrak{m}$, on which a group $G$ acts by ring
automorphisms. For $\sigma$ in the ramification group $G_n$ ($n \ge 0$), the unit
$\sigma(\varpi)/\varpi$ lies in $U^n = 1 + \mathfrak{m}^n$ (with $U^0 = B^\times$). -/
theorem uniformizerRatio_mem_principalUnits (hϖ : Irreducible ϖ) {n : ℕ} {σ : G}
    (hσ : σ ∈ ramificationGroup G (maximalIdeal B) n) :
    uniformizerRatio hϖ σ ∈ principalUnits B n :=
  uniformizerRatio_sub_one_mem hϖ hσ

/-- **The map $G_n \to U^n / U^{n+1}$.** Let $B$ be a discrete valuation ring with uniformizer
$\varpi$ and maximal ideal $\mathfrak{m}$, on which a group $G$ acts by ring automorphisms, and
let $U^i = 1 + \mathfrak{m}^i$ (with $U^0 = B^\times$). For $n \ge 0$, this is the group
homomorphism from the ramification group $G_n$ to $U^n / U^{n+1}$ sending $\sigma$ to the class
of $\sigma(\varpi)/\varpi$. -/
noncomputable def ramificationGroupUnitsHom (hϖ : Irreducible ϖ) (n : ℕ) :
    ramificationGroup G (maximalIdeal B) n →*
      principalUnits B n ⧸ (principalUnits B (n + 1)).subgroupOf (principalUnits B n) where
  toFun σ := (⟨uniformizerRatio hϖ (σ : G), uniformizerRatio_mem_principalUnits hϖ σ.2⟩ :
    principalUnits B n)
  map_one' := by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, mem_principalUnits_iff]
    simp
  map_mul' σ τ := by
    rw [← QuotientGroup.mk_mul, principalUnits_mk_eq_mk_iff]
    have hσ := σ.2
    rw [mem_ramificationGroup, Int.toNat_natCast_add_one] at hσ
    have h := (maximalIdeal B ^ (n + 1)).mul_mem_right (uniformizerRatio hϖ (σ : G) : B)
      (hσ (uniformizerRatio hϖ (τ : G) : B))
    simp only [Subgroup.coe_mul, Units.val_mul, val_uniformizerRatio_mul]
    convert h using 1
    ring

/-- The image of $\sigma$ under $G_n \to U^n / U^{n+1}$ is the class of
$\sigma(\varpi)/\varpi$. -/
theorem ramificationGroupUnitsHom_apply (hϖ : Irreducible ϖ) (n : ℕ)
    (σ : ramificationGroup G (maximalIdeal B) n) :
    ramificationGroupUnitsHom hϖ n σ =
      ((⟨uniformizerRatio hϖ (σ : G), uniformizerRatio_mem_principalUnits hϖ σ.2⟩ :
        principalUnits B n) :
        principalUnits B n ⧸ (principalUnits B (n + 1)).subgroupOf (principalUnits B n)) :=
  rfl

/-- **Independence of the uniformizer.** The map $G_n \to U^n / U^{n+1}$,
$\sigma \mapsto \sigma(\varpi)/\varpi$, is the same for any two uniformizers $\varpi, \varpi'$. -/
theorem ramificationGroupUnitsHom_eq (hϖ : Irreducible ϖ) {ϖ' : B} (hϖ' : Irreducible ϖ')
    (n : ℕ) : ramificationGroupUnitsHom (G := G) hϖ n = ramificationGroupUnitsHom hϖ' n := by
  refine MonoidHom.ext fun σ => ?_
  rw [ramificationGroupUnitsHom_apply, ramificationGroupUnitsHom_apply,
    principalUnits_mk_eq_mk_iff]
  exact uniformizerRatio_sub_uniformizerRatio_mem hϖ' hϖ σ.2

/-- The class of $\sigma(\varpi)/\varpi$ in $U^n / U^{n+1}$ is trivial if and only if
$\sigma(\varpi) - \varpi \in \mathfrak{m}^{n+2}$. -/
theorem ramificationGroupUnitsHom_eq_one_iff (hϖ : Irreducible ϖ) (n : ℕ)
    (σ : ramificationGroup G (maximalIdeal B) n) :
    ramificationGroupUnitsHom hϖ n σ = 1 ↔ (σ : G) • ϖ - ϖ ∈ maximalIdeal B ^ (n + 2) := by
  rw [ramificationGroupUnitsHom_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    mem_principalUnits_iff]
  exact uniformizerRatio_sub_one_mem_iff hϖ (σ : G) (n + 1)

/-- $G_{n+1}$ lies in the kernel of $G_n \to U^n / U^{n+1}$, with no further hypothesis. -/
theorem ramificationGroup_succ_subgroupOf_le_ker_ramificationGroupUnitsHom (hϖ : Irreducible ϖ)
    (n : ℕ) :
    (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
        (ramificationGroup G (maximalIdeal B) n) ≤
      (ramificationGroupUnitsHom hϖ n).ker := by
  intro σ hσ
  rw [Subgroup.mem_subgroupOf, mem_ramificationGroup] at hσ
  rw [MonoidHom.mem_ker, ramificationGroupUnitsHom_eq_one_iff]
  have h := hσ ϖ
  rwa [show ((n : ℤ) + 1 + 1).toNat = n + 2 by omega] at h

/-- **The kernel of $G_n \to U^n / U^{n+1}$ is $G_{n+1}$**, when $\varpi$ generates $B$ as an
algebra over a ring $A$ on which $G_0$ acts trivially. -/
theorem ker_ramificationGroupUnitsHom (hϖ : Irreducible ϖ) (n : ℕ) {A : Type*} [CommRing A]
    [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    (ramificationGroupUnitsHom hϖ n).ker =
      (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
        (ramificationGroup G (maximalIdeal B) n) := by
  ext σ
  have hσ0 : (σ : G) ∈ ramificationGroup G (maximalIdeal B) 0 :=
    ramificationGroup_antitone G _ (by omega) σ.2
  have h := mem_ramificationGroup_iff_uniformizerRatio_sub_one_mem hϖ hgen hσ0 (n + 1)
  rw [uniformizerRatio_sub_one_mem_iff, Nat.cast_add_one] at h
  rw [MonoidHom.mem_ker, ramificationGroupUnitsHom_eq_one_iff, Subgroup.mem_subgroupOf, h]

/-- **The map $\theta_n \colon G_n / G_{n+1} \to U^n / U^{n+1}$** (Fontaine–Ouyang, *Theory of
p-adic Galois Representations*, 2022 version (preface dated May 24, 2022), §1.3.1, p. 23,
Proposition 1.64, the map `(1.34)`). Let $B$ be a discrete valuation ring with uniformizer
$\varpi$ and maximal ideal $\mathfrak{m}$, on which a group $G$ acts by ring automorphisms, and
let $U^i = 1 + \mathfrak{m}^i$ (with $U^0 = B^\times$). For $n \ge 0$, $\theta_n$ is the group
homomorphism induced on $G_n / G_{n+1}$ by $\sigma \mapsto \sigma(\varpi)/\varpi$. It does not
depend on the uniformizer (`Ideal.ramificationGroupUnitsHom_eq`), and it is injective when
$\varpi$ generates $B$ as an algebra over a ring on which $G_0$ acts trivially
(`Ideal.ramificationQuotientUnitsHom_injective`). Fontaine–Ouyang state this for
$G = \operatorname{Gal}(L/K)$, $L/K$ a finite Galois extension of local fields; there the
generator hypothesis holds over $\mathcal{O}_{L_0}$, as $L/L_0$ is totally ramified (proof of
Proposition 1.62, p. 22), while here it is assumed. -/
noncomputable def ramificationQuotientUnitsHom (hϖ : Irreducible ϖ) (n : ℕ) :
    ramificationGroup G (maximalIdeal B) n ⧸
        (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
          (ramificationGroup G (maximalIdeal B) n) →*
      principalUnits B n ⧸ (principalUnits B (n + 1)).subgroupOf (principalUnits B n) :=
  QuotientGroup.lift _ (ramificationGroupUnitsHom hϖ n)
    (ramificationGroup_succ_subgroupOf_le_ker_ramificationGroupUnitsHom hϖ n)

/-- $\theta_n$ sends the class of $\sigma$ to the class of $\sigma(\varpi)/\varpi$. -/
theorem ramificationQuotientUnitsHom_mk (hϖ : Irreducible ϖ) (n : ℕ)
    (σ : ramificationGroup G (maximalIdeal B) n) :
    ramificationQuotientUnitsHom hϖ n (σ : ramificationGroup G (maximalIdeal B) n ⧸
        (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
          (ramificationGroup G (maximalIdeal B) n)) =
      ramificationGroupUnitsHom hϖ n σ :=
  rfl

/-- **$\theta_n$ is injective**, when $\varpi$ generates $B$ as an algebra over a ring $A$ on
which $G_0$ acts trivially. -/
theorem ramificationQuotientUnitsHom_injective (hϖ : Irreducible ϖ) (n : ℕ) {A : Type*}
    [CommRing A] [Algebra A B] [SMulCommClass (ramificationGroup G (maximalIdeal B) 0) A B]
    (hgen : Algebra.adjoin A {ϖ} = ⊤) :
    Function.Injective (ramificationQuotientUnitsHom (G := G) hϖ n) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  rw [ramificationQuotientUnitsHom_mk, ← MonoidHom.mem_ker,
    ker_ramificationGroupUnitsHom hϖ n hgen] at hx
  exact (QuotientGroup.eq_one_iff σ).mpr hx

/-- **Compatibility for $n \ge 1$.** Composing $\theta_n$ with the isomorphism
$U^n / U^{n+1} \cong \mathfrak{m}^n / \mathfrak{m}^{n+1}$, $u \mapsto u - 1$, gives the map
$G_n / G_{n+1} \to \mathfrak{m}^n / \mathfrak{m}^{n+1}$, $\sigma \mapsto \sigma(\varpi)/\varpi - 1$,
of `Ideal.ramificationQuotientHom`. -/
theorem principalUnitsQuotientEquiv_ramificationQuotientUnitsHom (hϖ : Irreducible ϖ) {n : ℕ}
    (hn : 1 ≤ n) (x : ramificationGroup G (maximalIdeal B) n ⧸
      (ramificationGroup G (maximalIdeal B) (n + 1)).subgroupOf
        (ramificationGroup G (maximalIdeal B) n)) :
    principalUnitsQuotientEquiv hn (ramificationQuotientUnitsHom hϖ n x) =
      ramificationQuotientHom hϖ hn x := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- **Compatibility for $n = 0$.** Mapping $U^0 / U^1$ to $B^\times / U^1$ and reducing modulo
$\mathfrak{m}$ turns $\theta_0$ into the map $G_0 / G_1 \to k^\times$,
$\sigma \mapsto \sigma(\varpi)/\varpi \bmod \mathfrak{m}$, of
`Ideal.ramificationQuotientZeroHom`. -/
theorem unitsQuotientPrincipalUnitsOneEquiv_map_ramificationQuotientUnitsHom
    (hϖ : Irreducible ϖ) (x : ramificationGroup G (maximalIdeal B) 0 ⧸
      (ramificationGroup G (maximalIdeal B) 1).subgroupOf
        (ramificationGroup G (maximalIdeal B) 0)) :
    unitsQuotientPrincipalUnitsOneEquiv B
        (QuotientGroup.map _ _ (principalUnits B 0).subtype (fun _ hu => hu)
          (ramificationQuotientUnitsHom hϖ 0 x)) =
      ramificationQuotientZeroHom hϖ x := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

end Ideal
