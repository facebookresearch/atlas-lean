/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Locally integer polynomial functions

A function on a set of integers is locally integer polynomial if it agrees with an integer
polynomial on every finite subset. Such a function vanishes everywhere if it has infinitely
many zeros. If its absolute value is bounded by $C|x|^d$ at infinitely many inputs, for a real
constant $C$ and a natural number $d$, it agrees everywhere with an integer polynomial.

## References

* Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025), Article A41,
  Definition 1, Lemmas 1, 3 and 4, Example 2, and Theorems 2, 3 (pp. 5–6) and 5.
* `MathlibExt.Algebra.Polynomial.LowDegreeInterpolant`, `mem_lifts_of_degree_lt_of_eval_eq`:
  the same monic-remainder argument preserves evaluation at the interpolation nodes.
-/

open Polynomial

namespace MetaMathlibExt

@[expose] public section

/-- **The ring $\mathrm{LIP}(U)$ of locally integer polynomial functions.** For
$U \subseteq \mathbb{Z}$, $\mathrm{LIP}(U)$ is the subring of the ring of all functions
$U \to \mathbb{Z}$ (with pointwise operations) consisting of the functions $f$ such that for
every finite subset $X \subseteq U$ there is a polynomial $p \in \mathbb{Z}[x]$ with $p(x) = f(x)$
for all $x \in X$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Definition 1 and Lemma 1 (both stated there for infinite $U$). -/
public def lipSubring (U : Set ℤ) : Subring (U → ℤ) where
  carrier := {f | ∀ X : Finset U, ∃ p : ℤ[X], ∀ x ∈ X, p.eval (x : ℤ) = f x}
  mul_mem' := by
    intro f g hf hg X
    obtain ⟨p, hp⟩ := hf X
    obtain ⟨q, hq⟩ := hg X
    exact ⟨p * q, fun x hx => by simp [hp x hx, hq x hx]⟩
  one_mem' := fun _ => ⟨1, by simp⟩
  add_mem' := by
    intro f g hf hg X
    obtain ⟨p, hp⟩ := hf X
    obtain ⟨q, hq⟩ := hg X
    exact ⟨p + q, fun x hx => by simp [hp x hx, hq x hx]⟩
  zero_mem' := fun _ => ⟨0, by simp⟩
  neg_mem' := by
    intro f hf X
    obtain ⟨p, hp⟩ := hf X
    exact ⟨-p, fun x hx => by simp [hp x hx]⟩

/-- **Membership in $\mathrm{LIP}(U)$.** For $U \subseteq \mathbb{Z}$ and $f : U \to \mathbb{Z}$,
$f$ lies in $\mathrm{LIP}(U)$ if and only if for every finite subset $X \subseteq U$ there is a
polynomial $p \in \mathbb{Z}[x]$ with $p(x) = f(x)$ for all $x \in X$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Definition 1. -/
public theorem mem_lipSubring_iff {U : Set ℤ} {f : U → ℤ} :
    f ∈ lipSubring U ↔ ∀ X : Finset U, ∃ p : ℤ[X], ∀ x ∈ X, p.eval (x : ℤ) = f x :=
  Iff.rfl

/-- **The triangular-number function is not LIP on the integers.** The function
$x \mapsto x(x+1)/2$ on $\mathbb{Z}$ (an integer, since $x(x+1)$ is even) does not belong to
$\mathrm{LIP}(\mathbb{Z})$: no integer polynomial $p$ takes the values $0, 0, 1$ at $-1, 0, 1$,
since $1 - (-1)$ must divide $p(1) - p(-1)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Section 1 and Example 2. -/
public theorem triangular_not_mem_lipSubring_univ :
    (fun x : (Set.univ : Set ℤ) => (x : ℤ) * ((x : ℤ) + 1) / 2) ∉ lipSubring Set.univ := by
  intro h
  obtain ⟨p, hp⟩ := h {⟨-1, trivial⟩, ⟨1, trivial⟩}
  have h1 := hp ⟨1, trivial⟩ (by simp)
  have h2 := hp ⟨-1, trivial⟩ (by simp)
  have hd := Polynomial.sub_dvd_eval_sub (1 : ℤ) (-1) p
  simp only at h1 h2
  rw [h1, h2] at hd
  norm_num at hd

/-- **The evaluation map from $\mathbb{Z}[x]$ to $\mathrm{LIP}(U)$.** For $U \subseteq \mathbb{Z}$,
the evaluation map is the ring homomorphism from $\mathbb{Z}[x]$ to the ring $\mathrm{LIP}(U)$ of
locally integer polynomial functions on $U$ that sends each integer polynomial $p$ to the function
$U \to \mathbb{Z}$, $u \mapsto p(u)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 1. -/
public noncomputable def polynomialToLIP (U : Set ℤ) : ℤ[X] →+* lipSubring U :=
  (RingHom.pi fun u : U => Polynomial.evalRingHom (u : ℤ)).codRestrict (lipSubring U)
    fun p _ => ⟨p, fun _ _ => rfl⟩

/-- **Values of the evaluation map into LIP(U).** For $U \subseteq \mathbb{Z}$, an integer
polynomial $p \in \mathbb{Z}[x]$ and $u \in U$, the image of $p$ under the evaluation map
$\mathbb{Z}[x] \to \mathrm{LIP}(U)$ takes the value $p(u)$ at $u$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 1. -/
@[simp] public theorem polynomialToLIP_apply (U : Set ℤ) (p : ℤ[X]) (u : U) :
    (polynomialToLIP U p : U → ℤ) u = p.eval (u : ℤ) :=
  rfl

/-- **Interpolation polynomial.** Let $X \subseteq \mathbb{Z}$ be finite and
$f : \mathbb{Z} \to \mathbb{Z}$. The interpolation polynomial $f_X \in \mathbb{Q}[x]$ of $f$ on $X$
is the Lagrange interpolation polynomial: the unique polynomial with rational coefficients of
degree less than $|X|$ such that $f_X(x) = f(x)$ for every $x \in X$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Section 1 and Definition 2. -/
public noncomputable def interpolationPoly (X : Finset ℤ) (f : ℤ → ℤ) : ℚ[X] :=
  Lagrange.interpolate X (fun z : ℤ => (z : ℚ)) fun z => (f z : ℚ)

/-- **The interpolation polynomial agrees with the function on its nodes.** Let
$X \subseteq \mathbb{Z}$ be finite and $f : \mathbb{Z} \to \mathbb{Z}$. The interpolation polynomial
$f_X \in \mathbb{Q}[x]$ of $f$ on $X$ satisfies $f_X(x) = f(x)$ for every $x \in X$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Section 1. -/
public theorem eval_interpolationPoly {X : Finset ℤ} (f : ℤ → ℤ) {x : ℤ} (hx : x ∈ X) :
    (interpolationPoly X f).eval (x : ℚ) = f x :=
  Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ h => Int.cast_injective h) hx

/-- **Degree bound for the interpolation polynomial.** Let $X \subseteq \mathbb{Z}$ be finite and
$f : \mathbb{Z} \to \mathbb{Z}$. The interpolation polynomial $f_X \in \mathbb{Q}[x]$ of $f$ on $X$
has degree less than $|X|$, where the zero polynomial has degree $-\infty$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Section 1. -/
public theorem degree_interpolationPoly_lt (X : Finset ℤ) (f : ℤ → ℤ) :
    (interpolationPoly X f).degree < X.card :=
  Lagrange.degree_interpolate_lt _ fun _ _ _ _ h => Int.cast_injective h

/-- **A locally integer polynomial function with infinitely many zeros is zero.** Let
$U \subseteq \mathbb{Z}$ and let $f : U \to \mathbb{Z}$ lie in the ring $\mathrm{LIP}(U)$ of
locally integer polynomial functions on $U$. If $f(x) = 0$ for infinitely many $x \in U$, then
$f(x) = 0$ for every $x \in U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 3 (`integers-2025-A41-lem-3`). -/
public theorem lip_eq_zero_of_infinite_zeros {U : Set ℤ} {f : U → ℤ}
    (hf : f ∈ lipSubring U) (h : {x : U | f x = 0}.Infinite) : f = 0 := by
  funext m
  have hfin := (Set.finite_Icc ((m : ℤ) - |f m|) (m + |f m|)).preimage
    (Subtype.val_injective (p := (· ∈ U))).injOn
  obtain ⟨x, hx, hfar⟩ := h.exists_notMem_finite hfin
  change f x = 0 at hx
  change ¬ ((m : ℤ) - |f m| ≤ x ∧ (x : ℤ) ≤ m + |f m|) at hfar
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf {m, x}
  have hdvd := Polynomial.sub_dvd_eval_sub (m : ℤ) x p
  rw [hp m (by simp), hp x (by simp), hx, sub_zero] at hdvd
  apply Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr hdvd)
  rw [lt_abs]
  omega

/-- **Locally integer polynomial functions on an infinite set form a domain.** For every infinite
$U \subseteq \mathbb{Z}$, the ring $\mathrm{LIP}(U)$ of locally integer polynomial functions
$U \to \mathbb{Z}$ is an integral domain.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 4 (`integers-2025-A41-lem-4`). -/
public theorem lipSubring_isDomain {U : Set ℤ} (hU : U.Infinite) :
    IsDomain (lipSubring U) := by
  have := hU.to_subtype
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, inferInstance⟩
  intro f g hfg
  have hcover : (Set.univ : Set U) ⊆ {x | f.val x = 0} ∪ {x | g.val x = 0} := by
    intro x _
    exact mul_eq_zero.mp (congrArg (fun h : lipSubring U => h.val x) hfg)
  obtain hf | hg := Set.infinite_union.mp (Set.infinite_univ.mono hcover)
  · exact Or.inl (Subtype.ext (lip_eq_zero_of_infinite_zeros f.property hf))
  · exact Or.inr (Subtype.ext (lip_eq_zero_of_infinite_zeros g.property hg))

/-- **Units of $\mathrm{LIP}(U)$.** For every infinite set $U \subseteq \mathbb{Z}$, the only
units of the ring $\mathrm{LIP}(U)$ of locally integer polynomial functions on $U$ are the
constant functions $1$ and $-1$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 4 (`integers-2025-A41-lem-4`). -/
public theorem lipSubring_units_eq {U : Set ℤ} (hU : U.Infinite)
    (u : (lipSubring U)ˣ) : u = 1 ∨ u = -1 := by
  have := lipSubring_isDomain hU
  have hsq : (u : lipSubring U) * u = 1 := by
    apply Subtype.ext
    funext x
    exact Int.isUnit_mul_self
      (u.isUnit.map ((Pi.evalRingHom (fun _ : U => ℤ) x).comp (lipSubring U).subtype))
  exact (mul_self_eq_one_iff.mp hsq).imp Units.ext Units.ext

/-- **LIP functions with infinitely many prime values are irreducible.** Let
$U \subseteq \mathbb{Z}$, and write $\mathrm{LIP}(U)$ for the ring of locally integer polynomial
functions on $U$: the functions $U \to \mathbb{Z}$ whose restriction to every finite subset of $U$
agrees with a polynomial with integer coefficients. Let $f \in \mathrm{LIP}(U)$. If $|f(x)|$ is a
prime number for infinitely many $x \in U$, then $f$ is irreducible in the ring $\mathrm{LIP}(U)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 2 (`integers-2025-A41-thm-2`). -/
public theorem irreducible_of_infinite_prime_values {U : Set ℤ} (f : lipSubring U)
    (h : {x : U | ((f : U → ℤ) x).natAbs.Prime}.Infinite) : Irreducible f := by
  constructor
  · intro hf
    obtain ⟨x, hx⟩ := h.nonempty
    exact (Int.prime_iff_natAbs_prime.mpr hx).not_isUnit
      (hf.map ((Pi.evalRingHom (fun _ : U => ℤ) x).comp (lipSubring U).subtype))
  · intro g k hfg
    have hcover : {x : U | (f.val x).natAbs.Prime} ⊆
        {x | IsUnit (g.val x)} ∪ {x | IsUnit (k.val x)} := by
      intro x hx
      exact (Int.prime_iff_natAbs_prime.mpr hx).irreducible.isUnit_or_isUnit
        (congrArg (fun a : lipSubring U => a.val x) hfg)
    have unit_of_infinite (a : lipSubring U) (ha : {x | IsUnit (a.val x)}.Infinite) :
        IsUnit a := by
      have hz : a * a - 1 = 0 := by
        apply Subtype.ext
        apply lip_eq_zero_of_infinite_zeros (a * a - 1).property
        exact ha.mono fun x hx => sub_eq_zero.mpr (Int.isUnit_mul_self hx)
      exact IsUnit.of_mul_eq_one a (sub_eq_zero.mp hz)
    exact (Set.infinite_union.mp (h.mono hcover)).imp (unit_of_infinite g) (unit_of_infinite k)

private theorem abs_intCast_eval_le (p : ℤ[X]) {d : ℕ} (hp : p.natDegree ≤ d)
    {x : ℤ} (hx : 1 ≤ |(x : ℝ)|) :
    |((p.eval x : ℤ) : ℝ)| ≤ (∑ i ∈ p.support, |(p.coeff i : ℝ)|) * |(x : ℝ)| ^ d := by
  rw [eval_eq_sum, sum_def, Int.cast_sum, Finset.sum_mul]
  simp only [Int.cast_mul, Int.cast_pow]
  calc
    _ ≤ ∑ i ∈ p.support, |(p.coeff i : ℝ) * (x : ℝ) ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx ((le_natDegree_of_mem_supp i hi).trans hp)) (abs_nonneg _)

/-- **A LIP function bounded by $C|x|^d$ infinitely often is a polynomial.** Let
$U \subseteq \mathbb{Z}$, let $C$ be a real number and $d \ge 0$ an integer, and let
$f \in \mathrm{LIP}(U)$. If $|f(x)| \le C|x|^d$ for infinitely many $x \in U$, then there is a
polynomial $p \in \mathbb{Z}[x]$ with $f(x) = p(x)$ for all $x \in U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 3 (`integers-2025-A41-thm-3`). -/
public theorem mem_range_polynomialToLIP_of_bound {U : Set ℤ} (C : ℝ) (d : ℕ)
    (f : lipSubring U)
    (h : {x : U | |(((f : U → ℤ) x : ℤ) : ℝ)| ≤ C * |((x : ℤ) : ℝ)| ^ d}.Infinite) :
    f ∈ (polynomialToLIP U).range := by
  classical
  obtain ⟨S, -, hS⟩ := h.exists_subset_card_eq (d + 1)
  let N := Lagrange.nodal S (fun u : U => (u : ℤ))
  have hN : N.Monic := Lagrange.nodal_monic
  have hdeg (q : ℤ[X]) : (q %ₘ N).degree < S.card :=
    (degree_modByMonic_lt q hN).trans_eq Lagrange.degree_nodal
  have hrem (q : ℤ[X]) (u : U) (hu : u ∈ S) : (q %ₘ N).eval (u : ℤ) = q.eval (u : ℤ) := by
    have hz : N.eval₂ (RingHom.id ℤ) (u : ℤ) = 0 := by
      simpa only [eval₂_id] using
        (show N.eval (u : ℤ) = 0 from Lagrange.eval_nodal_at_node hu)
    simpa only [eval₂_id] using eval₂_modByMonic_eq_self_of_root (p := q) hz
  obtain ⟨p₀, hp₀⟩ := mem_lipSubring_iff.mp f.property S
  let p := p₀ %ₘ N
  have hpdeg : p.natDegree ≤ d := by
    by_cases hp : p = 0
    · simp [hp]
    · have hd := hdeg p₀
      rw [hS, ← natDegree_lt_iff_degree_lt hp] at hd
      exact Nat.lt_succ_iff.mp hd
  -- Any local witness at the fixed nodes and one extra point has the same remainder.
  have hdvd (x : U) : N.eval (x : ℤ) ∣ f.val x - p.eval (x : ℤ) := by
    obtain ⟨q, hq⟩ := mem_lipSubring_iff.mp f.property (insert x S)
    have heq : q %ₘ N = p :=
      eq_of_degrees_lt_of_eval_index_eq S Subtype.val_injective.injOn (hdeg q) (hdeg p₀)
        fun u hu => (hrem q u hu).trans <| (hq u (Finset.mem_insert_of_mem hu)).trans <|
          (hp₀ u hu).symm.trans (hrem p₀ u hu).symm
    have heval := congrArg (eval (x : ℤ)) (modByMonic_add_div q N)
    rw [eval_add, heq, eval_mul, hq x (Finset.mem_insert_self _ _)] at heval
    exact ⟨(q /ₘ N).eval (x : ℤ), by rw [← heval, add_sub_cancel_left]⟩
  let B : ℝ := ∑ u ∈ S, |((u : ℤ) : ℝ)|
  let K : ℝ := ∑ i ∈ p.support, |(p.coeff i : ℝ)|
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (max (2 * B) ((2 : ℝ) ^ (d + 1) * (C + K))))
  let small : Set U := Subtype.val ⁻¹' Set.Icc (-(M : ℤ)) (M : ℤ)
  have hsmall : small.Finite := (Set.finite_Icc _ _).preimage Subtype.val_injective.injOn
  let g := f - polynomialToLIP U p
  have hg : {x : U | g.val x = 0}.Infinite := by
    refine (h.sdiff hsmall).mono ?_
    intro x hx
    have hfx : |(f.val x : ℝ)| ≤ C * |((x : ℤ) : ℝ)| ^ d := hx.1
    have hxM : (M : ℝ) < |((x : ℤ) : ℝ)| := by
      have hxM' : (M : ℤ) < |(x : ℤ)| := lt_of_not_ge fun hle => hx.2 (abs_le.mp hle)
      exact_mod_cast hxM'
    let t : ℝ := |((x : ℤ) : ℝ)|
    have hlarge : max 1 (max (2 * B) ((2 : ℝ) ^ (d + 1) * (C + K))) < t := hM.trans hxM
    have ht : 1 ≤ t := (le_max_left _ _).trans hlarge.le
    have hB : 2 * B ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge.le)
    have hC : (2 : ℝ) ^ (d + 1) * (C + K) < t :=
      (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hlarge)
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hlower : (t / 2) ^ (d + 1) ≤ |((N.eval (x : ℤ) : ℤ) : ℝ)| := by
      rw [Lagrange.eval_nodal, Int.cast_prod, Finset.abs_prod, ← hS, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun u hu => ?_
      rw [Int.cast_sub]
      have huB : |((u : ℤ) : ℝ)| ≤ B :=
        Finset.single_le_sum (f := fun u : U => |((u : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _) hu
      have htri := abs_add_le (((x : ℤ) : ℝ) - ((u : ℤ) : ℝ)) ((u : ℤ) : ℝ)
      rw [sub_add_cancel] at htri
      change t ≤ _ at htri
      linarith
    have hgap : (C + K) * t ^ d < (t / 2) ^ (d + 1) := by
      rw [div_pow, lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (d + 1)), pow_succ t]
      calc
        _ = ((2 : ℝ) ^ (d + 1) * (C + K)) * t ^ d := by ring
        _ < t * t ^ d := mul_lt_mul_of_pos_right hC (pow_pos ht0 _)
        _ = _ := mul_comm _ _
    have hlt : |((f.val x - p.eval (x : ℤ) : ℤ) : ℝ)| < |((N.eval (x : ℤ) : ℤ) : ℝ)| := by
      rw [Int.cast_sub]
      calc
        _ ≤ |(f.val x : ℝ)| + |((p.eval (x : ℤ) : ℤ) : ℝ)| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le (f.val x : ℝ) 0 ((p.eval (x : ℤ) : ℤ) : ℝ))
        _ ≤ (C + K) * t ^ d := by
          rw [add_mul]
          exact add_le_add hfx (abs_intCast_eval_le p hpdeg ht)
        _ < _ := hgap.trans_le hlower
    have hz := Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr (hdvd x)) (by exact_mod_cast hlt)
    change f.val x - (polynomialToLIP U p).val x = 0
    simpa only [polynomialToLIP_apply] using hz
  refine ⟨p, (sub_eq_zero.mp ?_).symm⟩
  exact Subtype.ext (lip_eq_zero_of_infinite_zeros g.property hg)

/-- **$\mathrm{LIP}(\mathbb{Z})$ is closed under the discrete derivative.** If $f$ lies in
$\mathrm{LIP}(\mathbb{Z})$, the ring of locally integer polynomial functions
$\mathbb{Z} \to \mathbb{Z}$, then so does the function $x \mapsto f(x) - f(x - 1)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 5 (`integers-2025-A41-thm-5`). -/
public theorem lip_univ_sub_shift {f : ↥(Set.univ : Set ℤ) → ℤ}
    (hf : f ∈ lipSubring Set.univ) :
    (fun x => f x - f ⟨(x : ℤ) - 1, Set.mem_univ _⟩) ∈ lipSubring Set.univ := by
  rw [mem_lipSubring_iff]
  intro S
  let shift (x : (Set.univ : Set ℤ)) : (Set.univ : Set ℤ) :=
    ⟨(x : ℤ) - 1, Set.mem_univ _⟩
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf (S ∪ S.image shift)
  refine ⟨p - p.comp (X - C 1), ?_⟩
  intro x hx
  have hshift : shift x ∈ S ∪ S.image shift :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem shift hx)
  rw [eval_sub, eval_comp, eval_sub, eval_X, eval_C, hp x (Finset.mem_union_left _ hx)]
  exact congrArg (f x - ·) (hp (shift x) hshift)

end

end MetaMathlibExt
