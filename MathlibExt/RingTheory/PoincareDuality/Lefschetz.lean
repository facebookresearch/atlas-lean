/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.Basic
public import MathlibExt.RingTheory.PoincareDuality.SubspaceSignature

/-!
# Hard Lefschetz and Hodge–Riemann for Poincaré duality algebras

Let `R` be a Poincaré duality algebra of dimension `r` (`IsPoincareDualityAlgebra A r deg`) and
`ℓ ∈ A 1`. Following K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial
geometries*, Ann. of Math. 188 (2018), Section 7.1 (numbered as in arXiv:1511.02888), we
prove:

* `IsPoincareDualityAlgebra.hardLefschetz_iff_nondegenerate` (AHK Proposition 7.5): `HL(ℓ)`
  holds if and only if every Hodge–Riemann form `Q_ℓ^q`, `2 q ≤ r`, is nondegenerate;
* `IsPoincareDualityAlgebra.hardLefschetz_of_hodgeRiemann`: `HR(ℓ)` implies `HL(ℓ)`;
* the Lefschetz decomposition under `HL(ℓ)`: `A (q + 1) = P (q + 1) ⊕ ℓ A q` for
  `2 (q + 1) ≤ r` (`primitive_sup_map`, `primitive_inf_map`), orthogonal for `Q_ℓ^(q+1)`
  (`hodgeRiemannPairing_primitive_mul`), with `dim P (q + 1) = dim A (q + 1) - dim A q`
  (`finrank_primitive_add`); hence `A q = ⊕_{j ≤ q} ℓ^(q-j) P j` for `2 q ≤ r`
  (`iSup_map_primitive`, `eq_zero_of_sum_pow_mul_primitive`), orthogonal for `Q_ℓ^q`
  (`hodgeRiemannPairing_pow_mul_primitive`), with
  `Q_ℓ^q (ℓ^(q-j) a, ℓ^(q-j) b) = (-1)^(q-j) Q_ℓ^j (a, b)` (`hodgeRiemannPairing_pow_mul`);
* `IsPoincareDualityAlgebra.hodgeRiemann_iff_signature` (AHK Proposition 7.6): `HR(ℓ)` holds if
  and only if every `Q_ℓ^q`, `2 q ≤ r`, is nondegenerate with
  `sigPos Q_ℓ^q = ∑_{i ≤ q} (-1)^i dim A (q - i)`. Since `sigPos + sigNeg = dim A q` for a
  nondegenerate form, this is AHK's signature formula
  `sigPos - sigNeg = ∑_{p ≤ q} (-1)^(q-p) (dim A p - dim A (p - 1))`.

The primitive subspace is `P q = {a ∈ A q | ℓ ^ (r - 2 q + 1) a = 0}` (`primitive`); the
Hodge–Riemann form is the restriction to `A q` of a bilinear form `hodgeRiemannPairing` on all
of `R`, which lets subspaces of different graded pieces be compared inside `R`.
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

open Module Finset LinearMap SubspaceSignature

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The bilinear form `(a, b) ↦ (-1) ^ q deg (a ℓ ^ (r - 2 q) b)` on all of `R`; its restriction
to `A q` is `hodgeRiemannForm A r deg ℓ q` (`hodgeRiemannForm_eq_restrict`). -/
noncomputable def hodgeRiemannPairing (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R) (q : ℕ) :
    LinearMap.BilinForm ℝ R :=
  LinearMap.mk₂ ℝ (fun a b => (-1 : ℝ) ^ q * deg (a * (ℓ ^ (r - 2 * q) * b)))
    (fun a a' b => by simp [add_mul, mul_add])
    (fun c a b => by simp [mul_left_comm])
    (fun a b b' => by simp [mul_add])
    (fun c a b => by simp [mul_left_comm])

/-- The value of the Hodge–Riemann pairing. -/
@[simp]
theorem hodgeRiemannPairing_apply (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R) (q : ℕ) (a b : R) :
    hodgeRiemannPairing r deg ℓ q a b = (-1 : ℝ) ^ q * deg (a * (ℓ ^ (r - 2 * q) * b)) :=
  rfl

/-- The Hodge–Riemann pairing is symmetric. -/
theorem hodgeRiemannPairing_isSymm (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R) (q : ℕ) :
    LinearMap.BilinForm.IsSymm (hodgeRiemannPairing r deg ℓ q) :=
  ⟨fun a b => by
    simp only [hodgeRiemannPairing_apply]
    congr 2
    ring⟩

/-- The Hodge–Riemann form on `A q` is the restriction of the Hodge–Riemann pairing. -/
theorem hodgeRiemannForm_eq_restrict (A : ℕ → Submodule ℝ R) (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R)
    (q : ℕ) :
    hodgeRiemannForm A r deg ℓ q = (hodgeRiemannPairing r deg ℓ q).restrict (A q) := by
  ext a b
  rfl

/-- Moving powers of `ℓ` across the Hodge–Riemann pairing: for `j + m = q` and `2 q ≤ r`,
`Q^q (ℓ^m a, ℓ^m b) = (-1)^m Q^j (a, b)`. -/
theorem hodgeRiemannPairing_pow_mul {r : ℕ} (deg : R →ₗ[ℝ] ℝ) (ℓ : R) {j m q : ℕ}
    (hjm : j + m = q) (hq : 2 * q ≤ r) (a b : R) :
    hodgeRiemannPairing r deg ℓ q (ℓ ^ m * a) (ℓ ^ m * b) =
      (-1 : ℝ) ^ m * hodgeRiemannPairing r deg ℓ j a b := by
  subst hjm
  simp only [hodgeRiemannPairing_apply]
  rw [show r - 2 * j = r - 2 * (j + m) + 2 * m by omega,
    show ℓ ^ m * a * (ℓ ^ (r - 2 * (j + m)) * (ℓ ^ m * b)) =
      a * (ℓ ^ (r - 2 * (j + m) + 2 * m) * b) by ring]
  ring

/-- The special case `m = 1` of `hodgeRiemannPairing_pow_mul`:
`Q^(q+1) (ℓ a, ℓ b) = - Q^q (a, b)` for `2 (q + 1) ≤ r`. -/
theorem hodgeRiemannPairing_mul_mul {r : ℕ} (deg : R →ₗ[ℝ] ℝ) (ℓ : R) {q : ℕ}
    (hq : 2 * (q + 1) ≤ r) (a b : R) :
    hodgeRiemannPairing r deg ℓ (q + 1) (ℓ * a) (ℓ * b) = -hodgeRiemannPairing r deg ℓ q a b := by
  have h := hodgeRiemannPairing_pow_mul deg ℓ (j := q) (m := 1) rfl hq a b
  rw [pow_one] at h
  rw [h]
  ring

/-- The primitive subspace `P q = {a ∈ A q | ℓ ^ (r - 2 q + 1) a = 0}`. -/
def primitive (A : ℕ → Submodule ℝ R) (r : ℕ) (ℓ : R) (q : ℕ) : Submodule ℝ R :=
  A q ⊓ LinearMap.ker (LinearMap.mulLeft ℝ (ℓ ^ (r - 2 * q + 1)))

/-- Membership in the primitive subspace. -/
theorem mem_primitive {A : ℕ → Submodule ℝ R} {r : ℕ} {ℓ : R} {q : ℕ} {a : R} :
    a ∈ primitive A r ℓ q ↔ a ∈ A q ∧ ℓ ^ (r - 2 * q + 1) * a = 0 := by
  simp [primitive]

/-- The primitive subspace `P q` is contained in `A q`. -/
theorem primitive_le (A : ℕ → Submodule ℝ R) (r : ℕ) (ℓ : R) (q : ℕ) :
    primitive A r ℓ q ≤ A q :=
  inf_le_left

/-- Let `R` be a commutative $\mathbb{R}$-algebra, `A` a family of real subspaces of `R`
indexed by $\mathbb{N}$, `r` a natural number, `deg` $: R \to \mathbb{R}$ a linear map,
$\ell \in R$ and $q \in \mathbb{N}$. For $a$ in the primitive subspace $P^{q+1}$
(`primitive A r ℓ (q + 1)`) and every $b \in R$, the Hodge–Riemann pairing $Q^{q+1}$ on `R`
(`hodgeRiemannPairing r deg ℓ (q + 1)`) satisfies $Q^{q+1}(a, \ell b) = 0$. -/
theorem hodgeRiemannPairing_primitive_mul {A : ℕ → Submodule ℝ R} {r : ℕ} (deg : R →ₗ[ℝ] ℝ)
    {ℓ : R} {q : ℕ} {a : R} (ha : a ∈ primitive A r ℓ (q + 1)) (b : R) :
    hodgeRiemannPairing r deg ℓ (q + 1) a (ℓ * b) = 0 := by
  simp only [hodgeRiemannPairing_apply]
  rw [show a * (ℓ ^ (r - 2 * (q + 1)) * (ℓ * b)) = ℓ ^ (r - 2 * (q + 1) + 1) * a * b by ring,
    (mem_primitive.mp ha).2, zero_mul, map_zero, mul_zero]

/-- Let `R` be a commutative $\mathbb{R}$-algebra, `A` a family of real subspaces of `R`
indexed by $\mathbb{N}$, `r` a natural number, `deg` $: R \to \mathbb{R}$ a linear map and
$\ell \in R$. For natural numbers $i < j \le q$ with $2q \le r$, every $a \in R$ and
every $b$ in the primitive subspace $P^j$ (`primitive A r ℓ j`), the Hodge–Riemann pairing
$Q^q$ on `R` (`hodgeRiemannPairing r deg ℓ q`) satisfies
$Q^q(\ell^{q-i} a, \ell^{q-j} b) = 0$. -/
theorem hodgeRiemannPairing_pow_mul_primitive {A : ℕ → Submodule ℝ R} {r : ℕ}
    (deg : R →ₗ[ℝ] ℝ) {ℓ : R} {q i j : ℕ} (hq : 2 * q ≤ r) (hij : i < j) (hjq : j ≤ q) (a : R)
    {b : R} (hb : b ∈ primitive A r ℓ j) :
    hodgeRiemannPairing r deg ℓ q (ℓ ^ (q - i) * a) (ℓ ^ (q - j) * b) = 0 := by
  have he : q - i + (r - 2 * q) + (q - j) = (j - i - 1) + (r - 2 * j + 1) := by omega
  simp only [hodgeRiemannPairing_apply]
  rw [show ℓ ^ (q - i) * a * (ℓ ^ (r - 2 * q) * (ℓ ^ (q - j) * b)) =
      a * ℓ ^ (q - i + (r - 2 * q) + (q - j)) * b by ring, he, pow_add,
    show a * (ℓ ^ (j - i - 1) * ℓ ^ (r - 2 * j + 1)) * b =
      a * ℓ ^ (j - i - 1) * (ℓ ^ (r - 2 * j + 1) * b) by ring,
    (mem_primitive.mp hb).2, mul_zero, map_zero, mul_zero]

/-- `HR(ℓ)` says exactly that each Hodge–Riemann pairing `Q^q`, `2 q ≤ r`, is positive definite
on the primitive subspace `P q`. -/
theorem hodgeRiemann_iff_primitive {A : ℕ → Submodule ℝ R} {r : ℕ} {deg : R →ₗ[ℝ] ℝ} {ℓ : R} :
    HodgeRiemann A r deg ℓ ↔ ∀ q, 2 * q ≤ r → ∀ a ∈ primitive A r ℓ q, a ≠ 0 →
      0 < hodgeRiemannPairing r deg ℓ q a a := by
  constructor
  · intro h q hq a ha hne
    rw [mem_primitive, pow_succ', mul_assoc] at ha
    exact h q hq a ha.1 hne ha.2
  · intro h q hq a ha hne h0
    exact h q hq a (by rw [mem_primitive, pow_succ', mul_assoc]; exact ⟨ha, h0⟩) hne

/-- For $q \in \mathbb{N}$, the alternating sum
$\sum_{i=0}^{q} (-1)^i \dim_{\mathbb{R}} V(q - i)$, an integer, of the dimensions of a family
`V` of real subspaces $V(k)$ (`V k`), $k \in \mathbb{N}$, of a real vector space `M`
(`finrank`, which is $0$ on an infinite-dimensional piece). -/
noncomputable def altDimSum {M : Type*} [AddCommGroup M] [Module ℝ M] (V : ℕ → Submodule ℝ M)
    (q : ℕ) : ℤ :=
  ∑ i ∈ range (q + 1), (-1 : ℤ) ^ i * finrank ℝ (V (q - i))

/-- `altDimSum V 0 = dim V 0`. -/
theorem altDimSum_zero {M : Type*} [AddCommGroup M] [Module ℝ M] (V : ℕ → Submodule ℝ M) :
    altDimSum V 0 = finrank ℝ (V 0) := by
  simp [altDimSum]

/-- `altDimSum V (q + 1) = dim V (q + 1) - altDimSum V q`. -/
theorem altDimSum_succ {M : Type*} [AddCommGroup M] [Module ℝ M] (V : ℕ → Submodule ℝ M)
    (q : ℕ) : altDimSum V (q + 1) = finrank ℝ (V (q + 1)) - altDimSum V q := by
  unfold altDimSum
  rw [sum_range_succ', pow_zero, one_mul, Nat.sub_zero]
  have : ∀ i ∈ Finset.range (q + 1), (-1 : ℤ) ^ (i + 1) * (finrank ℝ (V (q + 1 - (i + 1))) : ℤ) =
      -((-1 : ℤ) ^ i * finrank ℝ (V (q - i))) := fun i _ => by
    rw [Nat.add_sub_add_right, pow_succ]
    ring
  rw [sum_congr rfl this, sum_neg_distrib]
  ring

namespace IsPoincareDualityAlgebra

variable {A : ℕ → Submodule ℝ R} {r : ℕ} {deg : R →ₗ[ℝ] ℝ}
  (hA : IsPoincareDualityAlgebra A r deg) {ℓ : R}
include hA

/-- In a Poincaré duality algebra with grading `A`, $\ell a \in A^{q+1}$ for $q \in \mathbb{N}$,
$\ell \in A^1$ and $a \in A^q$, where $A^k$ is `A k`. -/
theorem mul_mem_succ (hℓ : ℓ ∈ A 1) {q : ℕ} {a : R} (ha : a ∈ A q) : ℓ * a ∈ A (q + 1) := by
  have := hA.mul_mem hℓ ha
  rwa [add_comm] at this

/-- In a Poincaré duality algebra of dimension `r` with grading `A`, for $\ell \in A^1$ and
$2q \le r$, multiplication by $\ell^{r-2q}$ maps $A^q$ into $A^{r-q}$, where $A^k$ is `A k`. -/
theorem lefschetz_mem (hℓ : ℓ ∈ A 1) {q : ℕ} (hq : 2 * q ≤ r) {a : R} (ha : a ∈ A q) :
    ℓ ^ (r - 2 * q) * a ∈ A (r - q) := by
  have := hA.mul_mem (hA.pow_mem hℓ (r - 2 * q)) ha
  rwa [show r - 2 * q + q = r - q by omega] at this

/-- In a Poincaré duality algebra of dimension `r` with grading `A` and degree map `deg`, for
$\ell \in A^1$, $a \in A^q$ and $2q \le r$, where $A^k$ is `A k`: $\ell^{r-2q} a = 0$
if and only if $a$ is orthogonal to all of $A^q$ for the Hodge–Riemann pairing $Q^q$ of $\ell$
(`hodgeRiemannPairing r deg ℓ q`): $Q^q(a, b) = 0$ for all $b \in A^q$. -/
theorem lefschetz_eq_zero_iff (hℓ : ℓ ∈ A 1) {q : ℕ} (hq : 2 * q ≤ r) {a : R} (ha : a ∈ A q) :
    ℓ ^ (r - 2 * q) * a = 0 ↔ ∀ b ∈ A q, hodgeRiemannPairing r deg ℓ q a b = 0 := by
  constructor
  · intro h b _
    rw [hodgeRiemannPairing_apply, show a * (ℓ ^ (r - 2 * q) * b) = ℓ ^ (r - 2 * q) * a * b by
      ring, h, zero_mul, map_zero, mul_zero]
  · intro h
    refine hA.eq_zero_of_deg_mul (r - q) (by omega) _ (hA.lefschetz_mem hℓ hq ha) fun b hb => ?_
    rw [show r - (r - q) = q by omega] at hb
    have h1 := h b hb
    rw [hodgeRiemannPairing_apply] at h1
    rw [show ℓ ^ (r - 2 * q) * a * b = a * (ℓ ^ (r - 2 * q) * b) by ring]
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (by norm_num))

/-- In a Poincaré duality algebra of dimension `r` with grading `A` and degree map `deg`, for
$\ell \in A^1$ (`A 1`) and $2q \le r$, the Hodge–Riemann form $Q^q$ of $\ell$
(`hodgeRiemannForm A r deg ℓ q`) is nondegenerate if and only if the Lefschetz operator
$a \mapsto \ell^{r - 2q} a$ is injective on $A^q$ (`A q`). -/
theorem nondegenerate_hodgeRiemannForm_iff (hℓ : ℓ ∈ A 1) {q : ℕ} (hq : 2 * q ≤ r) :
    (hodgeRiemannForm A r deg ℓ q).Nondegenerate ↔
      ∀ a ∈ A q, ℓ ^ (r - 2 * q) * a = 0 → a = 0 := by
  rw [hodgeRiemannForm_eq_restrict,
    nondegenerate_restrict_iff _ (hodgeRiemannPairing_isSymm r deg ℓ q)]
  constructor
  · intro h a ha h0
    exact h a ha ((hA.lefschetz_eq_zero_iff hℓ hq ha).mp h0)
  · intro h a ha h0
    exact h a ha ((hA.lefschetz_eq_zero_iff hℓ hq ha).mpr h0)

/-- In a Poincaré duality algebra of dimension `r` with grading `A`, for $\ell \in A^1$ (`A 1`),
the hard Lefschetz property `HardLefschetz A r ℓ` holds if and only if, for every $q$ with
$2q \le r$, the Lefschetz operator $a \mapsto \ell^{r-2q} a$ is injective on $A^q$ (`A q`). -/
theorem hardLefschetz_iff_injective (hℓ : ℓ ∈ A 1) :
    HardLefschetz A r ℓ ↔ ∀ q, 2 * q ≤ r → ∀ a ∈ A q, ℓ ^ (r - 2 * q) * a = 0 → a = 0 := by
  constructor
  · intro h q hq a ha h0
    obtain ⟨c, _, hc⟩ := h q hq 0 (zero_mem _)
    rw [hc a ⟨ha, h0⟩, hc 0 ⟨zero_mem _, by simp⟩]
  · intro h q hq b hb
    have := hA.finiteDimensional q
    have := hA.finiteDimensional (r - q)
    let f : A q →ₗ[ℝ] A (r - q) :=
      LinearMap.codRestrict (A (r - q)) ((LinearMap.mulLeft ℝ (ℓ ^ (r - 2 * q))) ∘ₗ (A q).subtype)
        fun a => hA.lefschetz_mem hℓ hq a.2
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro a ha
      rw [LinearMap.mem_ker] at ha
      rw [Submodule.mem_bot]
      exact Subtype.ext (h q hq a a.2 (congrArg Subtype.val ha))
    obtain ⟨a, ha⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hA.finrank_eq (show q ≤ r by omega))).mp hinj) ⟨b, hb⟩
    have hab : ℓ ^ (r - 2 * q) * (a : R) = b := congrArg Subtype.val ha
    refine ⟨a, ⟨a.2, hab⟩, ?_⟩
    rintro a' ⟨ha', hab'⟩
    have : ℓ ^ (r - 2 * q) * (a' - a) = 0 := by rw [mul_sub, hab', hab, sub_self]
    exact sub_eq_zero.mp (h q hq _ (sub_mem ha' a.2) this)

/-- **Hard Lefschetz via the Hodge–Riemann forms.** In a Poincaré duality algebra of dimension `r`
with grading `A` and degree map `deg`, for $\ell \in A^1$ (`A 1`), the hard Lefschetz property
`HardLefschetz A r ℓ` holds if and only if, for every $q$ with $2q \le r$,
the Hodge–Riemann form $Q^q$ of $\ell$ on $A^q$ (`hodgeRiemannForm A r deg ℓ q`) is
nondegenerate.

Source: K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of
Math. 188 (2018), Proposition 7.5. -/
theorem hardLefschetz_iff_nondegenerate (hℓ : ℓ ∈ A 1) :
    HardLefschetz A r ℓ ↔ ∀ q, 2 * q ≤ r → (hodgeRiemannForm A r deg ℓ q).Nondegenerate := by
  rw [hA.hardLefschetz_iff_injective hℓ]
  exact forall₂_congr fun q hq => (hA.nondegenerate_hodgeRiemannForm_iff hℓ hq).symm

/-- In a Poincaré duality algebra of dimension `r` with grading `A` and degree map `deg`, for
$\ell \in A^1$ (`A 1`), the Hodge–Riemann relations `HodgeRiemann A r deg ℓ` imply the hard
Lefschetz property `HardLefschetz A r ℓ`. -/
theorem hardLefschetz_of_hodgeRiemann (hℓ : ℓ ∈ A 1) (h : HodgeRiemann A r deg ℓ) :
    HardLefschetz A r ℓ := by
  rw [hA.hardLefschetz_iff_injective hℓ]
  intro q hq a ha h0
  by_contra hne
  have := h q hq a ha hne (by rw [h0, mul_zero])
  rw [h0, mul_zero, map_zero, mul_zero] at this
  exact lt_irrefl _ this

/-- In a Poincaré duality algebra of dimension `r` with grading `A`, for $\ell \in A^1$ (`A 1`),
every element of $A^0$ (`A 0`) is primitive: the primitive subspace $P^0$ (`primitive A r ℓ 0`)
equals $A^0$. -/
theorem primitive_zero (hℓ : ℓ ∈ A 1) : primitive A r ℓ 0 = A 0 := by
  refine le_antisymm (primitive_le A r ℓ 0) fun a ha => mem_primitive.mpr ⟨ha, ?_⟩
  exact hA.eq_zero_of_lt (show r < r - 2 * 0 + 1 + 0 by omega)
    (hA.mul_mem (hA.pow_mem hℓ _) ha)

/-- In a Poincaré duality algebra of dimension `r` with grading `A`, for $\ell \in A^1$ (`A 1`)
satisfying the hard Lefschetz property `HardLefschetz A r ℓ`, multiplication by $\ell$ is
injective on $A^q$ (`A q`) for every $q$ with $2q < r$. -/
theorem injOn_mulLeft (hℓ : ℓ ∈ A 1) (hHL : HardLefschetz A r ℓ) {q : ℕ} (hq : 2 * q < r) :
    Set.InjOn (LinearMap.mulLeft ℝ ℓ) (A q) := by
  intro a ha b hb hab
  simp only [LinearMap.mulLeft_apply] at hab
  refine sub_eq_zero.mp ((hA.hardLefschetz_iff_injective hℓ).mp hHL q hq.le _
    (sub_mem ha hb) ?_)
  rw [show r - 2 * q = r - 2 * q - 1 + 1 by omega, pow_succ, mul_assoc, mul_sub, hab, sub_self,
    mul_zero]

/-- In a Poincaré duality algebra of dimension `r` with grading `A`, for $\ell \in A^1$ (`A 1`)
satisfying the hard Lefschetz property `HardLefschetz A r ℓ` and $q \in \mathbb{N}$ with
$2(q + 1) \le r$, the primitive subspace $P^{q+1}$ (`primitive A r ℓ (q + 1)`) meets $\ell A^q$
only in $0$, where $\ell A^q$ is the image of $A^q$ (`A q`) under multiplication by $\ell$. -/
theorem primitive_inf_map (hℓ : ℓ ∈ A 1) (hHL : HardLefschetz A r ℓ) {q : ℕ}
    (hq : 2 * (q + 1) ≤ r) :
    primitive A r ℓ (q + 1) ⊓ (A q).map (LinearMap.mulLeft ℝ ℓ) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨hxP, a, ha, rfl⟩
  have h := (mem_primitive.mp hxP).2
  simp only [LinearMap.mulLeft_apply] at h ⊢
  rw [← mul_assoc, ← pow_succ, show r - 2 * (q + 1) + 1 + 1 = r - 2 * q by omega] at h
  rw [(hA.hardLefschetz_iff_injective hℓ).mp hHL q (by omega) a ha h, mul_zero]
  exact zero_mem _

/-- **Lefschetz decomposition, one step.** In a Poincaré duality algebra `R` of dimension `r` with
grading `A` and degree map `deg` (`IsPoincareDualityAlgebra A r deg`), let $\ell \in A^1$ satisfy
the hard Lefschetz property `HardLefschetz A r ℓ`. Then for every natural number $q$ with
$2(q + 1) \le r$, $A^{q+1} = P^{q+1} + \ell A^q$, where $A^k$ is `A k`, $P^{q+1}$
is the primitive subspace `primitive A r ℓ (q + 1)`, and $\ell A^q$ is the image of $A^q$ under
multiplication by $\ell$. -/
theorem primitive_sup_map (hℓ : ℓ ∈ A 1) (hHL : HardLefschetz A r ℓ) {q : ℕ}
    (hq : 2 * (q + 1) ≤ r) :
    primitive A r ℓ (q + 1) ⊔ (A q).map (LinearMap.mulLeft ℝ ℓ) = A (q + 1) := by
  refine le_antisymm (sup_le (primitive_le A r ℓ (q + 1)) ?_) fun x hx => ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact hA.mul_mem_succ hℓ ha
  · have hy : ℓ ^ (r - 2 * q - 1) * x ∈ A (r - q) := by
      have := hA.mul_mem (hA.pow_mem hℓ (r - 2 * q - 1)) hx
      rwa [show r - 2 * q - 1 + (q + 1) = r - q by omega] at this
    obtain ⟨a, ⟨ha, hay⟩, _⟩ := hHL q (by omega) _ hy
    rw [show x = (x - ℓ * a) + ℓ * a by ring]
    refine Submodule.add_mem_sup (mem_primitive.mpr ⟨sub_mem hx (hA.mul_mem_succ hℓ ha), ?_⟩)
      ⟨a, ha, rfl⟩
    rw [show r - 2 * (q + 1) + 1 = r - 2 * q - 1 by omega, mul_sub, ← mul_assoc, ← pow_succ,
      show r - 2 * q - 1 + 1 = r - 2 * q by omega, hay, sub_self]

/-- In a Poincaré duality algebra of dimension `r` with grading `A`, for $\ell \in A^1$ (`A 1`)
satisfying the hard Lefschetz property `HardLefschetz A r ℓ` and $q \in \mathbb{N}$ with
$2(q + 1) \le r$, the primitive subspace $P^{q+1}$ (`primitive A r ℓ (q + 1)`) satisfies
$\dim_{\mathbb{R}} P^{q+1} + \dim_{\mathbb{R}} A^q = \dim_{\mathbb{R}} A^{q+1}$ (`finrank`),
where $A^k$ is `A k`. -/
theorem finrank_primitive_add (hℓ : ℓ ∈ A 1) (hHL : HardLefschetz A r ℓ) {q : ℕ}
    (hq : 2 * (q + 1) ≤ r) :
    finrank ℝ (primitive A r ℓ (q + 1)) + finrank ℝ (A q) = finrank ℝ (A (q + 1)) := by
  have := hA.finiteDimensional_algebra
  have h := Submodule.finrank_sup_add_finrank_inf_eq (primitive A r ℓ (q + 1))
    ((A q).map (LinearMap.mulLeft ℝ ℓ))
  rw [hA.primitive_sup_map hℓ hHL hq, hA.primitive_inf_map hℓ hHL hq, finrank_bot, add_zero,
    ← (mapEquiv _ (hA.injOn_mulLeft hℓ hHL (by omega))).finrank_eq] at h
  exact h.symm

/-- **Lefschetz decomposition, spanning.** In a Poincaré duality algebra of dimension `r` with
grading `A`, for $\ell \in A^1$ satisfying the hard Lefschetz property `HardLefschetz A r ℓ`
and $2q \le r$, $A^q = \sum_{j=0}^{q} \ell^{q-j} P^j$, the sum of the images of the primitive
subspaces $P^j$ (`primitive A r ℓ j`) under multiplication by $\ell^{q-j}$,
where $A^k$ is `A k`. -/
theorem iSup_map_primitive (hℓ : ℓ ∈ A 1) (hHL : HardLefschetz A r ℓ) {q : ℕ}
    (hq : 2 * q ≤ r) :
    ⨆ j ∈ Finset.range (q + 1), (primitive A r ℓ j).map (LinearMap.mulLeft ℝ (ℓ ^ (q - j))) =
      A q := by
  induction q with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.mem_singleton, iSup_iSup_eq_left, Nat.sub_self,
      pow_zero,
      LinearMap.mulLeft_one, Submodule.map_id]
    exact hA.primitive_zero hℓ
  | succ q ih =>
    rw [Finset.range_add_one, Finset.iSup_insert, Nat.sub_self, pow_zero, LinearMap.mulLeft_one,
      Submodule.map_id]
    have h : ⨆ j ∈ Finset.range (q + 1),
        (primitive A r ℓ j).map (LinearMap.mulLeft ℝ (ℓ ^ (q + 1 - j))) =
          (A q).map (LinearMap.mulLeft ℝ ℓ) := by
      rw [← ih (by omega)]
      simp only [Submodule.map_iSup]
      refine iSup_congr fun j => iSup_congr fun hj => ?_
      rw [Finset.mem_range] at hj
      rw [← Submodule.map_comp, ← LinearMap.mulLeft_mul, ← pow_succ',
        show q - j + 1 = q + 1 - j by omega]
    rw [h, hA.primitive_sup_map hℓ hHL hq]

/-- **Lefschetz decomposition, independence.** In a Poincaré duality algebra `R` of dimension `r`
with grading `A` and degree map `deg` (`IsPoincareDualityAlgebra A r deg`), let $\ell \in A^1$
(`A 1`) satisfy the hard Lefschetz property `HardLefschetz A r ℓ`, and let $q$ be a natural number
with $2q \le r$. If a sequence $p : \mathbb{N} \to R$ satisfies $p_j \in P^j$ for every $j \le q$,
where $P^j$ is the primitive subspace `primitive A r ℓ j`, and $\sum_{j=0}^{q} \ell^{q-j} p_j = 0$,
then $p_j = 0$ for every $j \le q$. -/
theorem eq_zero_of_sum_pow_mul_primitive (hℓ : ℓ ∈ A 1) (hHL : HardLefschetz A r ℓ) {q : ℕ}
    (hq : 2 * q ≤ r) {p : ℕ → R} (hp : ∀ j ≤ q, p j ∈ primitive A r ℓ j)
    (hsum : ∑ j ∈ Finset.range (q + 1), ℓ ^ (q - j) * p j = 0) : ∀ j ≤ q, p j = 0 := by
  induction q with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa using hsum
  | succ q ih =>
    set t := ∑ j ∈ Finset.range (q + 1), ℓ ^ (q - j) * p j
    have ht : t ∈ A q := Submodule.sum_mem _ fun j hj => by
      rw [Finset.mem_range] at hj
      have := hA.mul_mem (hA.pow_mem hℓ (q - j)) (primitive_le A r ℓ j (hp j (by omega)))
      rwa [show q - j + j = q by omega] at this
    have hsplit : ∑ j ∈ Finset.range (q + 1 + 1), ℓ ^ (q + 1 - j) * p j = ℓ * t + p (q + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show q + 1 - j = q - j + 1 by omega, pow_succ', mul_assoc]
    rw [hsplit] at hsum
    have hmem : p (q + 1) ∈ primitive A r ℓ (q + 1) ⊓ (A q).map (LinearMap.mulLeft ℝ ℓ) :=
      ⟨hp (q + 1) le_rfl, ⟨-t, neg_mem ht, by
        simp only [LinearMap.mulLeft_apply, mul_neg]
        exact (eq_neg_of_add_eq_zero_right hsum).symm⟩⟩
    rw [hA.primitive_inf_map hℓ hHL hq, Submodule.mem_bot] at hmem
    rw [hmem, add_zero] at hsum
    have ht0 : t = 0 := hA.injOn_mulLeft hℓ hHL (q := q) (by omega) ht (zero_mem _)
      (by simpa using hsum)
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact ih (by omega) (fun j hj => hp j (by omega)) ht0 j (by omega)
    · exact hmem

/-- In a Poincaré duality algebra $R$ of dimension `r` with grading `A` and degree map `deg`,
for $\ell \in A^1$ (`A 1`) satisfying the hard Lefschetz property `HardLefschetz A r ℓ` and
$q \in \mathbb{N}$ with $2(q + 1) \le r$, let $Q^k$ be the Hodge–Riemann pairing
`hodgeRiemannPairing r deg ℓ k` on `R`.
Then the positive index (`sigPos`) of $Q^{q+1}$ restricted to $A^{q+1}$ is its positive index on
the primitive subspace $P^{q+1}$ (`primitive A r ℓ (q + 1)`) plus the negative index (`sigNeg`)
of $Q^q$ restricted to $A^q$, where $A^k$ is `A k`. -/
theorem sigPos_succ (hℓ : ℓ ∈ A 1) (hHL : HardLefschetz A r ℓ) {q : ℕ}
    (hq : 2 * (q + 1) ≤ r) :
    sigPos ((hodgeRiemannPairing r deg ℓ (q + 1)).restrict (A (q + 1))).toQuadraticMap =
      sigPos ((hodgeRiemannPairing r deg ℓ (q + 1)).restrict
        (primitive A r ℓ (q + 1))).toQuadraticMap +
      sigNeg ((hodgeRiemannPairing r deg ℓ q).restrict (A q)).toQuadraticMap := by
  have := hA.finiteDimensional_algebra
  rw [← hA.primitive_sup_map hℓ hHL hq,
    sigPos_restrict_sup _ (hodgeRiemannPairing_isSymm r deg ℓ (q + 1))
      (hA.primitive_inf_map hℓ hHL hq) ?_, sigNeg_restrict,
    sigPos_restrict_map (-hodgeRiemannPairing r deg ℓ q) (hodgeRiemannPairing r deg ℓ (q + 1))
      _ (hA.injOn_mulLeft hℓ hHL (by omega)) ?_]
  · intro x _ y _
    simp only [LinearMap.mulLeft_apply, LinearMap.neg_apply]
    exact hodgeRiemannPairing_mul_mul deg ℓ hq x y
  · rintro x hx _ ⟨b, -, rfl⟩
    exact hodgeRiemannPairing_primitive_mul deg hx b

/-- **Hodge–Riemann relations via signatures.** In a Poincaré duality algebra of dimension `r` with
grading `A` and degree map `deg`, for $\ell \in A^1$ (`A 1`), the Hodge–Riemann relations
`HodgeRiemann A r deg ℓ` hold if and only if, for every $q$ with $2q \le r$, the Hodge–Riemann
form $Q^q$ of $\ell$ on $A^q$ (`hodgeRiemannForm A r deg ℓ q`) is nondegenerate and its positive
index is $\sum_{i=0}^{q} (-1)^i \dim_{\mathbb{R}} A^{q-i}$ (`altDimSum A q`),
where $A^k$ is `A k`.

Source: K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of
Math. 188 (2018), Proposition 7.6. -/
theorem hodgeRiemann_iff_signature (hℓ : ℓ ∈ A 1) :
    HodgeRiemann A r deg ℓ ↔ ∀ q, 2 * q ≤ r → (hodgeRiemannForm A r deg ℓ q).Nondegenerate ∧
      (sigPos (hodgeRiemannForm A r deg ℓ q).toQuadraticMap : ℤ) = altDimSum A q := by
  have := hA.finiteDimensional_algebra
  have hsymm := hodgeRiemannPairing_isSymm r deg ℓ
  have hnd_iff := hA.hardLefschetz_iff_nondegenerate hℓ
  simp only [hodgeRiemannForm_eq_restrict] at hnd_iff ⊢
  constructor
  · intro hHR
    have hHL := hA.hardLefschetz_of_hodgeRiemann hℓ hHR
    have hnd := hnd_iff.mp hHL
    have hpos := hodgeRiemann_iff_primitive.mp hHR
    intro q hq
    refine ⟨hnd q hq, ?_⟩
    induction q with
    | zero =>
      rw [(sigPos_restrict_eq_finrank_iff _ _).mpr
        (by rw [← hA.primitive_zero hℓ]; exact hpos 0 hq), altDimSum_zero]
    | succ q ih =>
      have ih := ih (by omega)
      have h1 := sigPos_add_sigNeg_restrict _ (hsymm q) (hnd q (by omega))
      have h2 := hA.finrank_primitive_add hℓ hHL hq
      rw [hA.sigPos_succ hℓ hHL hq, (sigPos_restrict_eq_finrank_iff _ _).mpr (hpos (q + 1) hq),
        altDimSum_succ]
      omega
  · intro h
    have hHL := hnd_iff.mpr fun q hq => (h q hq).1
    rw [hodgeRiemann_iff_primitive]
    intro q hq
    rw [← sigPos_restrict_eq_finrank_iff]
    cases q with
    | zero =>
      have h0 := (h 0 hq).2
      rw [altDimSum_zero] at h0
      rw [hA.primitive_zero hℓ]
      exact_mod_cast h0
    | succ q =>
      have e := hA.sigPos_succ hℓ hHL hq
      have h1 := sigPos_add_sigNeg_restrict _ (hsymm q) (h q (by omega)).1
      have h2 := hA.finrank_primitive_add hℓ hHL hq
      have hq1 := (h (q + 1) hq).2
      have hq0 := (h q (by omega)).2
      rw [altDimSum_succ] at hq1
      omega

end IsPoincareDualityAlgebra

end MathlibExt.RingTheory.PoincareDuality
