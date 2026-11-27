/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.IntegralAtPrimes
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Jacobson.Ideal
public import MathlibExt.Logic.Diophantine
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The Jacobson radical of a semilocal subring of $\mathbb{Q}$, and Koenigsmann's Lemma 17

For a set $\Delta$ of primes, let $R = \bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$ be the
subring `Rat.integralAtPrimesSubring Δ` of $\mathbb{Q}$. If $\Delta$ is nonempty, the Jacobson
radical of $R$ is $J(R) = \bigcap_{\ell \in \Delta} \ell\,\mathbb{Z}_{(\ell)}$, the set
`Rat.idealAtPrimes Δ` (`Rat.mem_jacobson_integralAtPrimesSubring_iff`); finiteness of $\Delta$ is
not needed. For $\Delta = \emptyset$ the ring is $\mathbb{Q}$, whose Jacobson radical is $0$ while
`Rat.idealAtPrimes ∅` is all of $\mathbb{Q}$, so nonemptiness is needed.

J. Koenigsmann's set

$$\tilde R = \{x \in \mathbb{Q} \mid \neg \exists y \in J(R),\ x y = 1\}$$

is the union $\bigcup_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$ when $\Delta \ne \emptyset$
(Lemma 17(b), `Rat.setOf_forall_mul_ne_one_eq_iUnion` and, with the Jacobson radical itself,
`Rat.setOf_not_exists_mem_jacobson_mul_eq_one_eq_iUnion`), and $\tilde R = R$ when
$R = \mathbb{Z}_{(p)}$ (Lemma 17(c)). Again only $\Delta \ne \emptyset$ is used.

Lemma 17(a), that $\tilde R$ is defined by a universal formula when $J(R)$ is Diophantine, is
stated as: the complement of $\tilde R$ is Diophantine
(`Rat.isDiophantineSet_compl_setOf_not_exists_mem_jacobson_mul_eq_one`, from the general
`MetaMathlibExt.isDiophantineSet_compl_setOf_not_exists_mul_eq_one`).
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt

open MvPolynomial

/-- **Elements with an inverse in a Diophantine set form a Diophantine set.** Let
$\varphi : A \to R$ be a ring homomorphism of commutative rings and let $J \subseteq R$ be
Diophantine over $R$ with coefficients from $A$ through $\varphi$. Then the set
$\{x \in R \mid \exists y \in J,\ x y = 1\}$, the complement of
$\{x \in R \mid \neg\exists y \in J,\ x y = 1\}$, is Diophantine as well; so the latter set is
defined by a universal formula.

The proof: if $y \in J$ exactly when $P(y, z) = 0$ for some $z$, then $x$ has an inverse in $J$
exactly when $P(y, z) = 0$ and $x y - 1 = 0$ for some $y, z$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
<https://doi.org/10.4007/annals.2016.183.1.2>, read in the preprint arXiv:1011.3424v2,
p. 15, Lemma 17(a): "If $J(R)$ is diophantine in $\mathbb{Q}$ then $\tilde R$ is defined by a
universal formula in $\mathbb{Q}$", with proof "(a) is obvious from the definition of
$\tilde R$". -/
theorem isDiophantineSet_compl_setOf_not_exists_mul_eq_one {A R : Type*} [CommRing A]
    [CommRing R] (φ : A →+* R) {J : Set R} (hJ : IsDiophantineSet φ J) :
    IsDiophantineSet φ {x : R | ¬∃ y ∈ J, x * y = 1}ᶜ := by
  classical
  obtain ⟨n, P, hP⟩ := hJ
  set f : Fin 1 ⊕ Fin n → Fin 1 ⊕ Fin (n + 1) :=
    Sum.elim (fun _ => Sum.inr 0) (fun i => Sum.inr i.succ) with hf
  refine ⟨n + 1, insert (X (Sum.inl 0) * X (Sum.inr 0) - 1) (P.image (rename f)), fun x => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Finset.forall_mem_insert,
    Finset.forall_mem_image]
  constructor
  · rintro ⟨y, hyJ, hxy⟩
    obtain ⟨z, hz⟩ := (hP (fun _ => y)).1 hyJ
    refine ⟨Fin.cons y z, ?_, fun p hp => ?_⟩
    · simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_one, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, hxy, sub_self]
    rw [eval₂_rename]
    convert hz p hp using 2
    funext s
    rcases s with s | s <;> simp [hf]
  · rintro ⟨y', h1, h2⟩
    refine ⟨y' 0, (hP (fun _ => y' 0)).2 ⟨fun i => y' i.succ, fun p hp => ?_⟩, ?_⟩
    · have := h2 hp
      rw [eval₂_rename] at this
      convert this using 2
      funext s
      rcases s with s | s <;> rfl
    · simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_one, Sum.elim_inl, Sum.elim_inr,
        sub_eq_zero] at h1
      exact h1

end MetaMathlibExt

namespace Rat

/-- For $|z|_p < 1$, $|z + 1|_p = 1$. -/
private theorem padicNorm_add_one_of_lt_one {p : ℕ} [Fact p.Prime] {z : ℚ}
    (hz : padicNorm p z < 1) : padicNorm p (z + 1) = 1 := by
  have h1 : padicNorm p (1 : ℚ) = 1 := by simp
  rw [padicNorm.add_eq_max_of_ne (by rw [h1]; exact hz.ne), h1]
  exact max_eq_right hz.le

/-- $|t^{-1}|_p = |t|_p^{-1}$. -/
private theorem padicNorm_inv {p : ℕ} [Fact p.Prime] (t : ℚ) :
    padicNorm p t⁻¹ = (padicNorm p t)⁻¹ := by
  rw [inv_eq_one_div, padicNorm.div, padicNorm.one, one_div]

/-- A rational $t$ with $|t|_p \le 1$ is congruent modulo $p$ to a natural number. -/
private theorem exists_nat_padicNorm_sub_lt_one {p : ℕ} [Fact p.Prime] {t : ℚ}
    (ht : padicNorm p t ≤ 1) : ∃ m : ℕ, padicNorm p (t - m) < 1 := by
  have ht' : ‖(t : ℚ_[p])‖ ≤ 1 := by
    rw [Padic.eq_padicNorm]
    exact_mod_cast ht
  obtain ⟨m, -, hm⟩ := PadicInt.exists_mem_range
    (⟨(t : ℚ_[p]), (PadicInt.mem_subring_iff p).2 ht'⟩ : ℤ_[p])
  refine ⟨m, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hm
  have : ‖((t - m : ℚ) : ℚ_[p])‖ < 1 := by
    rw [Rat.cast_sub, Rat.cast_natCast]
    exact hm
  rw [Padic.eq_padicNorm] at this
  exact_mod_cast this

/-- **Units of $\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$.** For a nonempty set $\Delta$ of
primes, an element $x$ of the subring `Rat.integralAtPrimesSubring Δ` of $\mathbb{Q}$ is a unit if
and only if $|x|_\ell = 1$ for every $\ell \in \Delta$.

Finiteness of $\Delta$ is not needed; nonemptiness is, as for $\Delta = \emptyset$ the element $0$
satisfies the condition vacuously. -/
theorem isUnit_integralAtPrimesSubring_iff {Δ : Set Nat.Primes} (hΔ : Δ.Nonempty)
    (x : integralAtPrimesSubring Δ) :
    IsUnit x ↔ ∀ p ∈ Δ, padicNorm (p : ℕ) (x : ℚ) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩ p hp
    have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    have h1 : ((u : integralAtPrimesSubring Δ) : ℚ) * ((u⁻¹ : (integralAtPrimesSubring Δ)ˣ) :
        integralAtPrimesSubring Δ) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
    have hn := congrArg (padicNorm (p : ℕ)) h1
    rw [padicNorm.mul, padicNorm.one] at hn
    have ha : padicNorm (p : ℕ) ((u : integralAtPrimesSubring Δ) : ℚ) ≤ 1 :=
      (u : integralAtPrimesSubring Δ).prop p hp
    have hb : padicNorm (p : ℕ) (((u⁻¹ : (integralAtPrimesSubring Δ)ˣ) :
        integralAtPrimesSubring Δ) : ℚ) ≤ 1 := (u⁻¹ : (integralAtPrimesSubring Δ)ˣ).1.prop p hp
    have ha0 := padicNorm.nonneg (p := (p : ℕ)) ((u : integralAtPrimesSubring Δ) : ℚ)
    have hb0 := padicNorm.nonneg (p := (p : ℕ))
      (((u⁻¹ : (integralAtPrimesSubring Δ)ˣ) : integralAtPrimesSubring Δ) : ℚ)
    nlinarith
  · intro h
    obtain ⟨p₀, hp₀⟩ := hΔ
    have hx0 : (x : ℚ) ≠ 0 := by
      intro h0
      have := h p₀ hp₀
      rw [h0, padicNorm.zero] at this
      exact zero_ne_one this
    have hinv : (x : ℚ)⁻¹ ∈ integralAtPrimesSubring Δ := fun p hp => by
      have : Fact (p : ℕ).Prime := ⟨p.prop⟩
      rw [padicNorm_inv, h p hp, inv_one]
    exact (Submonoid.isUnit_iff_of_ne_zero hx0).mpr hinv

/-- **The Jacobson radical of $\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$.** Let $\Delta$ be a
nonempty set of primes and $R$ the subring `Rat.integralAtPrimesSubring Δ` of $\mathbb{Q}$, the
rationals $t$ with $|t|_\ell \le 1$ for all $\ell \in \Delta$. An element $x$ of $R$ lies in the
Jacobson radical $J(R)$ of $R$ if and only if $|x|_\ell < 1$ for every $\ell \in \Delta$, that is,
$J(R) = \bigcap_{\ell \in \Delta} \ell\,\mathbb{Z}_{(\ell)}$.

Finiteness of $\Delta$ (that $R$ is semilocal) is not needed. Nonemptiness is: for
$\Delta = \emptyset$, $R = \mathbb{Q}$ has $J(R) = 0$, while every rational satisfies the condition.

The proof uses that $x \in J(R)$ if and only if $x y + 1$ is a unit for every $y \in R$, and that
the units of $R$ are the $t$ with $|t|_\ell = 1$ for $\ell \in \Delta$
(`Rat.isUnit_integralAtPrimesSubring_iff`). If $|x|_\ell = 1$ for some $\ell \in \Delta$, a
natural number $y \equiv -x^{-1} \pmod{\ell}$ gives $|x y + 1|_\ell < 1$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
<https://doi.org/10.4007/annals.2016.183.1.2>, read in the preprint arXiv:1011.3424v2,
p. 15, proof of Lemma 17(b): "Then for all $l \in \Delta$, $v_l(x) < 0$, and hence
$y := x^{-1} \in \bigcap_{l \in \Delta} l\,\mathbb{Z}_{(l)} = J(R)$", for a semilocal subring
"$R = \bigcap_{l \in \Delta} \mathbb{Z}_{(l)}$ for some finite $\Delta \subseteq \mathbb{P}$"
(Step 4, p. 15). -/
theorem mem_jacobson_integralAtPrimesSubring_iff (Δ : Set Nat.Primes) (hΔ : Δ.Nonempty)
    (x : integralAtPrimesSubring Δ) :
    x ∈ Ideal.jacobson (⊥ : Ideal (integralAtPrimesSubring Δ)) ↔ (x : ℚ) ∈ idealAtPrimes Δ := by
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
  constructor
  · intro h p hp
    have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    refine lt_of_le_of_ne (x.prop p hp) fun hx1 => ?_
    have hx0 : (x : ℚ) ≠ 0 := by
      intro h0
      rw [h0, padicNorm.zero] at hx1
      exact zero_ne_one hx1
    obtain ⟨m, hm⟩ := exists_nat_padicNorm_sub_lt_one (p := (p : ℕ)) (t := -(x : ℚ)⁻¹)
      (by rw [padicNorm.neg, padicNorm_inv, hx1, inv_one])
    have hu := (isUnit_integralAtPrimesSubring_iff hΔ _).1 (h (m : integralAtPrimesSubring Δ)) p hp
    have he : (((x * (m : integralAtPrimesSubring Δ) + 1 : integralAtPrimesSubring Δ)) : ℚ) =
        -(x : ℚ) * (-(x : ℚ)⁻¹ - m) := by
      push_cast
      field_simp
      ring
    rw [he, padicNorm.mul, padicNorm.neg, hx1, one_mul] at hu
    exact hm.ne hu
  · intro hx y
    rw [isUnit_integralAtPrimesSubring_iff hΔ]
    intro p hp
    have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    push_cast
    refine padicNorm_add_one_of_lt_one ?_
    rw [padicNorm.mul]
    calc padicNorm (p : ℕ) (x : ℚ) * padicNorm (p : ℕ) (y : ℚ) ≤
          padicNorm (p : ℕ) (x : ℚ) * 1 :=
          mul_le_mul_of_nonneg_left (y.prop p hp) (padicNorm.nonneg _)
      _ < 1 := by rw [mul_one]; exact hx p hp

/-- **The Jacobson radical of $\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$, as a subset of
$\mathbb{Q}$.** For a nonempty set $\Delta$ of primes, the image in $\mathbb{Q}$ of the Jacobson
radical of the subring `Rat.integralAtPrimesSubring Δ` is
`Rat.idealAtPrimes Δ` $= \bigcap_{\ell \in \Delta} \ell\,\mathbb{Z}_{(\ell)}$.

Finiteness of $\Delta$ is not needed.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2, p. 15, proof of Lemma 17(b):
"$\bigcap_{l \in \Delta} l\,\mathbb{Z}_{(l)} = J(R)$". -/
theorem image_jacobson_integralAtPrimesSubring (Δ : Set Nat.Primes) (hΔ : Δ.Nonempty) :
    ((↑) : integralAtPrimesSubring Δ → ℚ) ''
        (Ideal.jacobson (⊥ : Ideal (integralAtPrimesSubring Δ)) : Set (integralAtPrimesSubring Δ)) =
      idealAtPrimes Δ := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_jacobson_integralAtPrimesSubring_iff Δ hΔ x).1 hx
  · intro ht
    refine ⟨⟨t, idealAtPrimes_subset_integralAtPrimes Δ ht⟩, ?_, rfl⟩
    exact (mem_jacobson_integralAtPrimesSubring_iff Δ hΔ _).2 ht

/-- **Koenigsmann's Lemma 17(b).** Let $\Delta$ be a nonempty set of primes. The set of rationals
$x$ such that $x y \ne 1$ for every $y \in \bigcap_{\ell \in \Delta} \ell\,\mathbb{Z}_{(\ell)}$
(`Rat.idealAtPrimes Δ`, the Jacobson radical of $R = \bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$
by `Rat.image_jacobson_integralAtPrimesSubring`) is

$$\tilde R = \bigcup_{\ell \in \Delta} \mathbb{Z}_{(\ell)}.$$

The source assumes $\Delta$ finite; the proof does not use it. Nonemptiness is needed: for
$\Delta = \emptyset$ the left side is $\{0\}$ and the right side is empty.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
<https://doi.org/10.4007/annals.2016.183.1.2>, read in the preprint arXiv:1011.3424v2,
p. 15, Step 4: "Let $R$ be a semilocal subring of $\mathbb{Q}$, i.e.,
$R = \bigcap_{l \in \Delta} \mathbb{Z}_{(l)}$ for some finite $\Delta \subseteq \mathbb{P}$. Define
$\tilde R := \{x \in \mathbb{Q} \mid \neg\exists y \in J(R) \text{ with } x \cdot y = 1\}$", and
Lemma 17(b): "$\tilde R = \bigcup_{l \in \Delta} \mathbb{Z}_{(l)}$, provided $\Delta \ne \emptyset$,
i.e., provided $R \ne \mathbb{Q}$." -/
theorem setOf_forall_mul_ne_one_eq_iUnion {Δ : Set Nat.Primes} (hΔ : Δ.Nonempty) :
    {x : ℚ | ∀ y ∈ idealAtPrimes Δ, x * y ≠ 1} = ⋃ p ∈ Δ, integralAtPrimes {p} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro h
    by_contra hx
    push Not at hx
    have hgt : ∀ p ∈ Δ, 1 < padicNorm (p : ℕ) x := fun p hp => by
      have := hx p hp
      simp only [integralAtPrimes, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq] at this
      exact not_le.1 this
    obtain ⟨p₀, hp₀⟩ := hΔ
    have hx0 : x ≠ 0 := by
      intro h0
      have := hgt p₀ hp₀
      rw [h0, padicNorm.zero] at this
      exact absurd this (by norm_num)
    refine h x⁻¹ (fun p hp => ?_) (mul_inv_cancel₀ hx0)
    have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    rw [padicNorm_inv]
    exact inv_lt_one_of_one_lt₀ (hgt p hp)
  · rintro ⟨p, hp, hx⟩ y hy hxy
    have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    have hx' : padicNorm (p : ℕ) x ≤ 1 := hx p rfl
    have h1 := congrArg (padicNorm (p : ℕ)) hxy
    rw [padicNorm.mul, padicNorm.one] at h1
    have : padicNorm (p : ℕ) x * padicNorm (p : ℕ) y < 1 :=
      calc padicNorm (p : ℕ) x * padicNorm (p : ℕ) y ≤ 1 * padicNorm (p : ℕ) y :=
            mul_le_mul_of_nonneg_right hx' (padicNorm.nonneg _)
        _ < 1 := by rw [one_mul]; exact hy p hp
    exact this.ne h1

/-- **Koenigsmann's Lemma 17(b), with the Jacobson radical.** Let $\Delta$ be a nonempty set of
primes and $R$ the subring `Rat.integralAtPrimesSubring Δ`
$= \bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$ of $\mathbb{Q}$. Then

$$\tilde R = \{x \in \mathbb{Q} \mid \neg \exists y \in J(R),\ x y = 1\} =
  \bigcup_{\ell \in \Delta} \mathbb{Z}_{(\ell)},$$

where $J(R)$ is the image in $\mathbb{Q}$ of the Jacobson radical `Ideal.jacobson ⊥` of $R$.

The source assumes $\Delta$ finite; the proof does not use it.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2, p. 15, Step 4: "Define
$\tilde R := \{x \in \mathbb{Q} \mid \neg\exists y \in J(R) \text{ with } x \cdot y = 1\}$", and
Lemma 17(b): "$\tilde R = \bigcup_{l \in \Delta} \mathbb{Z}_{(l)}$, provided $\Delta \ne \emptyset$,
i.e., provided $R \ne \mathbb{Q}$." -/
theorem setOf_not_exists_mem_jacobson_mul_eq_one_eq_iUnion {Δ : Set Nat.Primes}
    (hΔ : Δ.Nonempty) :
    {x : ℚ | ¬∃ y ∈ ((↑) : integralAtPrimesSubring Δ → ℚ) ''
        (Ideal.jacobson (⊥ : Ideal (integralAtPrimesSubring Δ)) :
          Set (integralAtPrimesSubring Δ)), x * y = 1} =
      ⋃ p ∈ Δ, integralAtPrimes {p} := by
  rw [image_jacobson_integralAtPrimesSubring Δ hΔ, ← setOf_forall_mul_ne_one_eq_iUnion hΔ]
  ext x
  simp

/-- **Koenigsmann's Lemma 17(c).** For a prime $p$, the set of rationals $x$ such that $x y \ne 1$
for every $y \in p\,\mathbb{Z}_{(p)}$ (`Rat.idealAtPrimes {p}`, the Jacobson radical of
$\mathbb{Z}_{(p)}$) is $\mathbb{Z}_{(p)}$ itself: $\tilde R = R$ for $R = \mathbb{Z}_{(p)}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2, p. 15, Lemma 17(c): "In particular, if
$R = \mathbb{Z}_{(p)}$ for some $p \in \mathbb{P}$ then $\tilde R = R$." -/
theorem setOf_forall_mul_ne_one_eq_integralAtPrimes_singleton (p : Nat.Primes) :
    {x : ℚ | ∀ y ∈ idealAtPrimes {p}, x * y ≠ 1} = integralAtPrimes {p} := by
  rw [setOf_forall_mul_ne_one_eq_iUnion (Set.singleton_nonempty p), Set.biUnion_singleton]

/-- **Koenigsmann's Lemma 17(c), with the Jacobson radical.** For a prime $p$ and
$R = \mathbb{Z}_{(p)}$, the subring `Rat.integralAtPrimesSubring {p}` of $\mathbb{Q}$,

$$\tilde R = \{x \in \mathbb{Q} \mid \neg \exists y \in J(R),\ x y = 1\} = R,$$

where $J(R)$ is the image in $\mathbb{Q}$ of the Jacobson radical `Ideal.jacobson ⊥` of $R$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2, p. 15, Lemma 17(c): "In particular, if
$R = \mathbb{Z}_{(p)}$ for some $p \in \mathbb{P}$ then $\tilde R = R$." -/
theorem setOf_not_exists_mem_jacobson_mul_eq_one_singleton (p : Nat.Primes) :
    {x : ℚ | ¬∃ y ∈ ((↑) : integralAtPrimesSubring {p} → ℚ) ''
        (Ideal.jacobson (⊥ : Ideal (integralAtPrimesSubring {p})) :
          Set (integralAtPrimesSubring {p})), x * y = 1} =
      (integralAtPrimesSubring {p} : Set ℚ) := by
  rw [setOf_not_exists_mem_jacobson_mul_eq_one_eq_iUnion (Set.singleton_nonempty p),
    Set.biUnion_singleton, coe_integralAtPrimesSubring]

/-- **Koenigsmann's Lemma 17(a).** Let $\Delta$ be a set of primes, $R$ the subring
`Rat.integralAtPrimesSubring Δ` $= \bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$ of
$\mathbb{Q}$, and $J(R) \subseteq \mathbb{Q}$ the image of its Jacobson radical. If $J(R)$ is
Diophantine over $\mathbb{Q}$ (with coefficients from $A$ through $\varphi : A \to \mathbb{Q}$),
then the complement of

$$\tilde R = \{x \in \mathbb{Q} \mid \neg \exists y \in J(R),\ x y = 1\}$$

is Diophantine; that is, $\tilde R$ is defined by a universal formula. A notion of universal
definability is not formalized here, so the statement is through the complement.

Neither finiteness nor nonemptiness of $\Delta$ is needed.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2, p. 15, Lemma 17(a): "If $J(R)$ is diophantine
in $\mathbb{Q}$ then $\tilde R$ is defined by a universal formula in $\mathbb{Q}$." -/
theorem isDiophantineSet_compl_setOf_not_exists_mem_jacobson_mul_eq_one {A : Type*} [CommRing A]
    (φ : A →+* ℚ) (Δ : Set Nat.Primes)
    (hJ : MetaMathlibExt.IsDiophantineSet φ (((↑) : integralAtPrimesSubring Δ → ℚ) ''
      (Ideal.jacobson (⊥ : Ideal (integralAtPrimesSubring Δ)) :
        Set (integralAtPrimesSubring Δ)))) :
    MetaMathlibExt.IsDiophantineSet φ
      {x : ℚ | ¬∃ y ∈ ((↑) : integralAtPrimesSubring Δ → ℚ) ''
        (Ideal.jacobson (⊥ : Ideal (integralAtPrimesSubring Δ)) :
          Set (integralAtPrimesSubring Δ)), x * y = 1}ᶜ :=
  MetaMathlibExt.isDiophantineSet_compl_setOf_not_exists_mul_eq_one φ hJ

end Rat
