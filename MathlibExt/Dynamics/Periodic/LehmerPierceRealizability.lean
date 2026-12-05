/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3
-/
module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.RingTheory.Polynomial.MulModLinearResultant
import MathlibExt.NumberTheory.Recurrences.FibonacciPrimeDivisibility
import MathlibExt.NumberTheory.Padics.FibonomialPrimePowerValuation
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Lehmer--Pierce, Fibonacci, and Bernoulli-denominator local realizability

Realizability means periodic-point counting for an endomorphism; `primePowerPart`
is the prime-power part. The proof proceeds through
cycles, local-to-global, determinant bridge, torus,
fixed-point count, Sylow card, Lehmer--Pierce local,
apparition, binomial expansion, Fibonacci LTE,
rank of apparition, Fibonacci local, Bernoulli valuations,
Bernoulli local, assembly.
-/

open scoped Matrix

namespace MetaMathlibExt

/-- A sequence `u` is realizable when some map `T : X → X` has exactly `u n`
points fixed by `Tⁿ` for each `n ≥ 1`. -/
public def IsRealizable (u : ℕ → ℕ) : Prop :=
  ∃ (X : Type) (T : X → X), ∀ n : ℕ, 0 < n →
    ∃ (_ : Finite {x : X // (T^[n]) x = x}),
      Nat.card {x : X // (T^[n]) x = x} = u n

/-- The `p`-power part of `u`: `p ^ padicValNat p (u n)`, and `0` where
`u n = 0`. -/
public def primePowerPart (u : ℕ → ℕ) (p : ℕ) : ℕ → ℕ :=
  fun n => if u n = 0 then 0 else p ^ padicValNat p (u n)

/-- The `p`-power part of `u` is realizable. -/
public def IsLocallyRealizableAt (u : ℕ → ℕ) (p : ℕ) : Prop :=
  IsRealizable (primePowerPart u p)

/-- `primePowerPart` vanishes where the sequence vanishes. -/
public theorem primePowerPart_of_eq_zero (u : ℕ → ℕ) (p n : ℕ) (h : u n = 0) :
    primePowerPart u p n = 0 := by
  simp [primePowerPart, h]

/-- `primePowerPart` is the `p`-adic prime power where the sequence is nonzero. -/
public theorem primePowerPart_of_ne_zero (u : ℕ → ℕ) (p n : ℕ) (h : u n ≠ 0) :
    primePowerPart u p n = p ^ padicValNat p (u n) := by
  simp [primePowerPart, h]

/-- Local realizability is realizability of the prime-power part. -/
public theorem isLocallyRealizableAt_iff (u : ℕ → ℕ) (p : ℕ) :
    IsLocallyRealizableAt u p ↔ IsRealizable (primePowerPart u p) :=
  Iff.rfl

/-- Every divisor-block index is nonzero. -/
private instance lprDivNeZero (n : ℕ) (k : ↥(Nat.divisors n)) : NeZero k.1 :=
  ⟨by
    intro h0'
    have hm := Nat.mem_divisors.mp k.2
    rw [h0'] at hm
    rcases hm.1 with ⟨t, ht⟩
    rw [zero_mul] at ht
    exact hm.2 ht⟩

/-- Finiteness of divisor-block fibers. -/
private instance lprDivFiber (c : ℕ → ℕ) (n : ℕ) (k : ↥(Nat.divisors n)) :
    Finite (Fin (c k.1) × ZMod k.1) :=
  Finite.of_fintype _

/-- Iterates of the disjoint-union-of-cycles map. -/
private theorem lprCycle_iterate (c : ℕ → ℕ) (k : ℕ)
    (x : Σ _m : ℕ, Fin (c _m) × ZMod _m) :
    ((fun y => (⟨y.1, y.2.1, y.2.2 + 1⟩ :
      Σ _m : ℕ, Fin (c _m) × ZMod _m))^[k]) x =
      ⟨x.1, x.2.1, x.2.2 + (k : ZMod x.1)⟩ := by
  induction k generalizing x with
  | zero =>
    cases x with
    | mk m p =>
      cases p with
      | mk i j =>
        rw [Function.iterate_zero_apply]
        simp
  | succ k ih =>
    cases x with
    | mk m p =>
      cases p with
      | mk i j =>
        rw [Function.iterate_succ_apply, ih]
        have h3 : (j + 1 : ZMod m) + (k : ZMod m) =
            j + ((k + 1 : ℕ) : ZMod m) := by
          push_cast
          ring
        change (⟨m, i, (j + 1 : ZMod m) + (k : ZMod m)⟩ :
            Σ _m : ℕ, Fin (c _m) × ZMod _m) =
          ⟨m, i, j + ((k + 1 : ℕ) : ZMod m)⟩
        rw [h3]

/-- Divisor sums are realizable, via disjoint unions of cycles. -/
private theorem lprRealizable_divisor_sum (c : ℕ → ℕ) :
    IsRealizable (fun n => ∑ m ∈ Nat.divisors n, m * c m) := by
  classical
  refine ⟨Σ _m : ℕ, Fin (c _m) × ZMod _m,
    (fun y => (⟨y.1, y.2.1, y.2.2 + 1⟩ :
      Σ _m : ℕ, Fin (c _m) × ZMod _m)),
    fun n hn => ?_⟩
  have hiter : ∀ (k : ℕ) (x : Σ _m : ℕ, Fin (c _m) × ZMod _m),
      ((fun y => (⟨y.1, y.2.1, y.2.2 + 1⟩ :
        Σ _m : ℕ, Fin (c _m) × ZMod _m))^[k]) x =
        ⟨x.1, x.2.1, x.2.2 + (k : ZMod x.1)⟩ :=
    fun k x => lprCycle_iterate c k x
  have hfix : ∀ x : Σ _m : ℕ, Fin (c _m) × ZMod _m,
      ((fun y => (⟨y.1, y.2.1, y.2.2 + 1⟩ :
        Σ _m : ℕ, Fin (c _m) × ZMod _m))^[n]) x = x ↔
        ((n : ℕ) : ZMod x.1) = 0 := by
    intro x
    cases x with
    | mk m p =>
      cases p with
      | mk i j =>
        rw [hiter n ⟨m, i, j⟩]
        change (⟨m, i, j + (n : ZMod m)⟩ : Σ _m : ℕ, Fin (c _m) × ZMod _m) =
            ⟨m, i, j⟩ ↔ ((n : ℕ) : ZMod m) = 0
        constructor
        · intro h
          have h2 : (i, j + (n : ZMod m)) = (i, j) :=
            eq_of_heq (Sigma.mk.inj_iff.mp h).2
          have h3 : j + (n : ZMod m) = j := (Prod.ext_iff.mp h2).2
          have h4 : j + (n : ZMod m) = j + 0 := by rw [h3, add_zero]
          exact add_left_cancel_iff.mp h4
        · intro h
          rw [h]
          simp
  let e : {x : Σ _m : ℕ, Fin (c _m) × ZMod _m //
      ((fun y => (⟨y.1, y.2.1, y.2.2 + 1⟩ :
        Σ _m : ℕ, Fin (c _m) × ZMod _m))^[n]) x = x} ≃
      Σ _k : ↥(Nat.divisors n), Fin (c _k.1) × ZMod _k.1 :=
    { toFun := fun x => by
        have hdvd : x.1.1 ∣ n :=
          (ZMod.natCast_eq_zero_iff n _).mp ((hfix x.1).mp x.2)
        have hmem : x.1.1 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩
        exact ⟨⟨x.1.1, hmem⟩, x.1.2.1, x.1.2.2⟩,
      invFun := fun y => ⟨⟨y.1.1, y.2.1, y.2.2⟩, by
        rw [hfix, ZMod.natCast_eq_zero_iff]
        exact (Nat.mem_divisors.mp y.1.2).1⟩,
      left_inv := fun x => by
        cases x with
        | mk x hx =>
          cases x with
          | mk m p =>
            cases p with
            | mk i j =>
              rfl,
      right_inv := fun y => by
        cases y with
        | mk k q =>
          cases k with
          | mk k hk =>
            cases q with
            | mk i j =>
              rfl }
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  change Nat.card {x : Σ _m : ℕ, Fin (c _m) × ZMod _m //
      ((fun y => (⟨y.1, y.2.1, y.2.2 + 1⟩ :
        Σ _m : ℕ, Fin (c _m) × ZMod _m))^[n]) x = x} =
    ∑ m ∈ Nat.divisors n, m * c m
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin, Nat.card_zmod]
  refine (Finset.sum_coe_sort (Nat.divisors n) (fun k => c k * k)).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  show c k * k = k * c k
  exact mul_comm _ _

/-- Prime-divisor index equivalence for the local-to-global argument. -/
private def lprPrimeIdx (u : ℕ → ℕ) (n : ℕ) (hn0 : u n ≠ 0) :
    {q : Nat.Primes // q.val ∣ u n} ≃ ↥((u n).primeFactors) :=
  { toFun := fun q => ⟨q.1.val, Nat.mem_primeFactors.mpr ⟨q.1.property, q.2, hn0⟩⟩,
    invFun := fun k => ⟨⟨k.1, Nat.prime_of_mem_primeFactors k.2⟩,
      Nat.dvd_of_mem_primeFactors k.2⟩,
    left_inv := fun q => by cases q with | mk q hq => rfl,
    right_inv := fun k => by cases k with | mk k hk => rfl }

/-- Everywhere locally realizable (with no zeros) implies realizable. -/
private theorem lprRealizable_of_forall_prime_local (u : ℕ → ℕ)
    (hu : ∀ n : ℕ, 0 < n → u n ≠ 0)
    (hloc : ∀ p : ℕ, Nat.Prime p → IsRealizable (primePowerPart u p)) :
    IsRealizable u := by
  classical
  have hloc' : ∀ q : Nat.Primes, ∃ (X : Type) (T : X → X), ∀ m : ℕ, 0 < m →
      ∃ (_ : Finite {x : X // (T^[m]) x = x}),
        Nat.card {x : X // (T^[m]) x = x} = primePowerPart u ↑q m :=
    fun q => hloc ↑q q.property
  choose X T hT using hloc'
  refine ⟨(∀ q : Nat.Primes, X q), (fun x q => T q (x q)), fun n hn => ?_⟩
  have hiter : ∀ (k : ℕ) (x : ∀ q : Nat.Primes, X q),
      ((fun x q => T q (x q))^[k]) x = fun q => ((T q)^[k]) (x q) := by
    intro k x
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply, ih]
  have hSq : ∀ q : Nat.Primes, ∃ (_ : Finite {x : X q // ((T q)^[n]) x = x}),
      Nat.card {x : X q // ((T q)^[n]) x = x} = primePowerPart u ↑q n :=
    fun q => hT q n hn
  have hcard : ∀ q : Nat.Primes,
      Nat.card {x : X q // ((T q)^[n]) x = x} = primePowerPart u ↑q n := by
    intro q
    obtain ⟨_, hc⟩ := hSq q
    exact hc
  let e1 : {x : (∀ q : Nat.Primes, X q) // ((fun x q => T q (x q))^[n]) x = x} ≃
      (∀ q : Nat.Primes, {x : X q // ((T q)^[n]) x = x}) :=
    { toFun := fun x q => ⟨x.1 q, by
        have hx : ((fun x q => T q (x q))^[n]) x.1 = fun q => ((T q)^[n]) (x.1 q) :=
          hiter n x.1
        have c := congrFun x.2 q
        rw [hx] at c
        exact c⟩,
      invFun := fun y => ⟨fun q => (y q).1, by
        rw [hiter]
        exact funext fun q => (y q).2⟩,
      left_inv := fun x => by cases x with | mk x hx => rfl,
      right_inv := fun y => by funext q; rfl }
  have h1 : ∀ q₀ : {q : Nat.Primes // ¬ (q.val ∣ u n)},
      Nat.card {x : X q₀.1 // ((T q₀.1)^[n]) x = x} = 1 := by
    intro q₀
    rw [hcard q₀.1]
    change (if u n = 0 then (0 : ℕ) else
      (q₀.1.val) ^ padicValNat (q₀.1.val) (u n)) = 1
    rw [ite_eq_right (hu n hn), Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd q₀.2, pow_zero]
  have hsq : ∀ q₀ : {q : Nat.Primes // ¬ (q.val ∣ u n)},
      Subsingleton {x : X q₀.1 // ((T q₀.1)^[n]) x = x} ∧
      Nonempty {x : X q₀.1 // ((T q₀.1)^[n]) x = x} :=
    fun q₀ => Nat.card_eq_one_iff_unique.mp (h1 q₀)
  have hsub : Subsingleton
      (∀ q₀ : {q : Nat.Primes // ¬ (q.val ∣ u n)},
        {x : X q₀.1 // ((T q₀.1)^[n]) x = x}) :=
    ⟨fun f g => funext fun q₀ => @Subsingleton.elim _ (hsq q₀).1 (f q₀) (g q₀)⟩
  have hne : Nonempty
      (∀ q₀ : {q : Nat.Primes // ¬ (q.val ∣ u n)},
        {x : X q₀.1 // ((T q₀.1)^[n]) x = x}) :=
    ⟨fun q₀ => Classical.choice (hsq q₀).2⟩
  have hcardN : Nat.card
      (∀ q₀ : {q : Nat.Primes // ¬ (q.val ∣ u n)},
        {x : X q₀.1 // ((T q₀.1)^[n]) x = x}) = 1 :=
    @Nat.card_unique _ hne hsub
  have hFdiv : Fintype {q : Nat.Primes // q.val ∣ u n} :=
    @Fintype.ofFinite _ (@Finite.of_equiv _ _ _ (lprPrimeIdx u n (hu n hn)).symm)
  have hterm : ∀ q₀ : {q : Nat.Primes // q.val ∣ u n},
      Nat.card {x : X q₀.1 // ((T q₀.1)^[n]) x = x} =
        (q₀.1.val) ^ padicValNat (q₀.1.val) (u n) := by
    intro q₀
    rw [hcard q₀.1]
    change (if u n = 0 then (0 : ℕ) else
      (q₀.1.val) ^ padicValNat (q₀.1.val) (u n)) = _
    rw [ite_eq_right (hu n hn)]
  have hfact : ∏ k ∈ (u n).primeFactors, k ^ padicValNat k (u n) = u n := by
    have h0 := Nat.prod_factorization_pow_eq_self (hu n hn)
    have hsup : ((u n).factorization.prod fun x1 x2 => x1 ^ x2) =
        ∏ x ∈ (u n).factorization.support, x ^ (u n).factorization x :=
      Finsupp.prod_of_support_subset _ (le_refl _) _ (fun i _ => pow_zero _)
    rw [hsup, Nat.support_factorization] at h0
    refine (Finset.prod_congr rfl (fun k hk => ?_)).trans h0
    show k ^ padicValNat k (u n) = k ^ (u n).factorization k
    rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hk), Nat.padicValNat_def]
  have hreidx := @Fintype.prod_equiv _ _ _ hFdiv _ _
    (lprPrimeIdx u n (hu n hn))
    (fun q₀ : {q : Nat.Primes // q.val ∣ u n} =>
      (q₀.1.val) ^ padicValNat (q₀.1.val) (u n))
    (fun k : ↥((u n).primeFactors) => (k.1) ^ padicValNat (k.1) (u n))
    (fun q₀ => rfl)
  have hcoerce := Finset.prod_coe_sort (u n).primeFactors
    (fun k => k ^ padicValNat k (u n))
  have hcardD : Nat.card
      (∀ q₀ : {q : Nat.Primes // q.val ∣ u n},
        {x : X q₀.1 // ((T q₀.1)^[n]) x = x}) = u n := by
    rw [@Nat.card_pi _ _ hFdiv]
    refine (Finset.prod_congr rfl (fun q₀ _ => hterm q₀)).trans ?_
    refine hreidx.trans ?_
    refine hcoerce.trans ?_
    exact hfact
  let e12 := e1.trans
    (Equiv.piEquivPiSubtypeProd (fun q : Nat.Primes => q.val ∣ u n) _)
  have hcardF : Nat.card
      {x : (∀ q : Nat.Primes, X q) // ((fun x q => T q (x q))^[n]) x = x} = u n := by
    rw [Nat.card_congr e12, Nat.card_prod, hcardD, hcardN, mul_one]
  have hfinF : Finite
      {x : (∀ q : Nat.Primes, X q) // ((fun x q => T q (x q))^[n]) x = x} :=
    Nat.finite_of_card_ne_zero (by rw [hcardF]; exact hu n hn)
  exact ⟨hfinF, hcardF⟩

/-- Remainder respects equality up to multiples of a monic divisor. -/
private theorem lprModEq (f a b : Polynomial ℤ) (hf : f.Monic) (h : f ∣ a - b) :
    Polynomial.modByMonic a f = Polynomial.modByMonic b f := by
  obtain ⟨k, hk⟩ := h
  have hdeg : (Polynomial.modByMonic b f).degree < f.degree :=
    Polynomial.degree_modByMonic_lt _ hf
  have huniq := Polynomial.div_modByMonic_unique ((b /ₘ f) + k)
    (Polynomial.modByMonic b f) hf
    ⟨by
      calc Polynomial.modByMonic b f + f * ((b /ₘ f) + k)
          = (Polynomial.modByMonic b f + f * (b /ₘ f)) + f * k := by ring
        _ = b + (a - b) := by rw [Polynomial.modByMonic_add_div b f, hk]
        _ = a := by ring, hdeg⟩
  exact huniq.2

/-- Multiplying by a reduced factor stays reduced after one more reduction. -/
private theorem lprModMulKey (f a b : Polynomial ℤ) (hf : f.Monic) :
    Polynomial.modByMonic (a * (Polynomial.modByMonic b f)) f =
      Polynomial.modByMonic (a * b) f := by
  apply lprModEq _ _ _ hf
  have hb := Polynomial.modByMonic_add_div b f
  have hb' : Polynomial.modByMonic b f = b - f * (b /ₘ f) := by
    calc Polynomial.modByMonic b f
        = (Polynomial.modByMonic b f + f * (b /ₘ f)) - f * (b /ₘ f) := by ring
      _ = b - f * (b /ₘ f) := by rw [hb]
  refine ⟨-(a * (b /ₘ f)), ?_⟩
  rw [hb']
  ring

/-- Subtraction distributes through the remainder (up to reduction). -/
private theorem lprModSubKey (f a b : Polynomial ℤ) (hf : f.Monic) :
    Polynomial.modByMonic (a - b) f =
      Polynomial.modByMonic
        ((Polynomial.modByMonic a f) - (Polynomial.modByMonic b f)) f := by
  apply lprModEq _ _ _ hf
  have ha := Polynomial.modByMonic_add_div a f
  have hb := Polynomial.modByMonic_add_div b f
  have ha' : Polynomial.modByMonic a f = a - f * (a /ₘ f) := by
    calc Polynomial.modByMonic a f
        = (Polynomial.modByMonic a f + f * (a /ₘ f)) - f * (a /ₘ f) := by ring
      _ = a - f * (a /ₘ f) := by rw [ha]
  have hb' : Polynomial.modByMonic b f = b - f * (b /ₘ f) := by
    calc Polynomial.modByMonic b f
        = (Polynomial.modByMonic b f + f * (b /ₘ f)) - f * (b /ₘ f) := by ring
      _ = b - f * (b /ₘ f) := by rw [hb]
  refine ⟨(a /ₘ f) - (b /ₘ f), ?_⟩
  rw [ha', hb']
  ring

/-- Powers of "multiply by X mod f" act as multiplication by `X^n`. -/
private theorem lprMulModLinear_pow (f : Polynomial ℤ) (hf : f.Monic) (n : ℕ)
    (p : ↥(Polynomial.degreeLT ℤ f.natDegree)) :
    ((((Polynomial.mulModLinear f hf Polynomial.X)^n) p :
      ↥(Polynomial.degreeLT ℤ f.natDegree)) : Polynomial ℤ) =
      Polynomial.modByMonic (Polynomial.X^n * (p : Polynomial ℤ)) f := by
  induction n generalizing p with
  | zero =>
    simp only [pow_zero, one_mul, Module.End.one_apply]
    have hmem : (p : Polynomial ℤ).degree < f.degree := by
      rw [Polynomial.degree_eq_natDegree hf.ne_zero]
      exact Polynomial.mem_degreeLT.mp p.2
    exact ((Polynomial.modByMonic_eq_self_iff hf).mpr hmem).symm
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, Polynomial.mulModLinear_coe]
    have hexp : Polynomial.X^(n+1) * (p : Polynomial ℤ) =
        Polynomial.X^n * (Polynomial.X * (p : Polynomial ℤ)) := by ring
    rw [hexp]
    exact lprModMulKey f _ _ hf

/-- Multiplication by `X^n - 1 mod f` is `L^n - 1`. -/
private theorem lprMulModLinear_sub (f : Polynomial ℤ) (hf : f.Monic) (n : ℕ) :
    Polynomial.mulModLinear f hf (Polynomial.X^n - 1) =
      (Polynomial.mulModLinear f hf Polynomial.X)^n - 1 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [Polynomial.mulModLinear_coe, LinearMap.sub_apply, Module.End.one_apply]
  change Polynomial.modByMonic ((Polynomial.X^n - 1) * (p : Polynomial ℤ)) f =
    (((((Polynomial.mulModLinear f hf Polynomial.X)^n) p :
      ↥(Polynomial.degreeLT ℤ f.natDegree)) : Polynomial ℤ) - (p : Polynomial ℤ))
  rw [lprMulModLinear_pow f hf n p]
  have hmem : (p : Polynomial ℤ).degree < f.degree := by
    rw [Polynomial.degree_eq_natDegree hf.ne_zero]
    exact Polynomial.mem_degreeLT.mp p.2
  have hself : Polynomial.modByMonic (p : Polynomial ℤ) f = (p : Polynomial ℤ) :=
    (Polynomial.modByMonic_eq_self_iff hf).mpr hmem
  have hexp : (Polynomial.X^n - 1) * (p : Polynomial ℤ) =
      (Polynomial.X^n * (p : Polynomial ℤ)) - (p : Polynomial ℤ) := by ring
  rw [hexp, lprModSubKey f _ _ hf, hself]
  have hdeg : ((Polynomial.modByMonic (Polynomial.X^n * (p : Polynomial ℤ)) f) -
      (p : Polynomial ℤ)).degree < f.degree := by
    calc ((Polynomial.modByMonic (Polynomial.X^n * (p : Polynomial ℤ)) f) -
          (p : Polynomial ℤ)).degree
        ≤ max (Polynomial.modByMonic (Polynomial.X^n * (p : Polynomial ℤ)) f).degree
          (p : Polynomial ℤ).degree := Polynomial.degree_sub_le _ _
      _ < f.degree := max_lt_iff.mpr
        ⟨Polynomial.degree_modByMonic_lt _ hf, hmem⟩
  exact (Polynomial.modByMonic_eq_self_iff hf).mpr hdeg

/-- The Lehmer--Pierce term as a matrix determinant. -/
private theorem lprExistsMatrix (f : Polynomial ℤ) (hf : f.Monic) :
    ∃ A : Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ,
      ∀ n : ℕ, (A^n - 1).det =
        Polynomial.resultant f (Polynomial.X^n - 1) := by
  set e := Polynomial.degreeLTEquiv ℤ f.natDegree with he
  set L := Polynomial.mulModLinear f hf Polynomial.X with hL
  set F : Module.End ℤ (Fin f.natDegree → ℤ) := e ∘ₗ L ∘ₗ e.symm with hF
  have hFpow : ∀ n : ℕ, F^n = e ∘ₗ (L^n) ∘ₗ e.symm := by
    intro n
    apply LinearMap.ext
    intro v
    induction n generalizing v with
    | zero => simp [hF]
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, ih]
      simp only [hF, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, Module.End.mul_apply]
  have hApow : ∀ n : ℕ, (LinearMap.toMatrix' F)^n =
      LinearMap.toMatrix' (F^n) := by
    intro n
    induction n with
    | zero => simp only [pow_zero, LinearMap.toMatrix'_one]
    | succ n ih => simp only [pow_succ, ih, LinearMap.toMatrix'_mul]
  have hAsub : ∀ n : ℕ, (LinearMap.toMatrix' F)^n - 1 =
      LinearMap.toMatrix' (F^n - 1) := by
    intro n
    simp only [hApow n, ← LinearMap.toMatrix'_one, ← map_sub]
  have hHSub : ∀ n : ℕ, F^n - 1 = e ∘ₗ ((L^n) - 1) ∘ₗ e.symm := by
    intro n
    rw [hFpow n]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Module.End.one_apply,
      map_sub, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  refine ⟨LinearMap.toMatrix' F, fun n => ?_⟩
  have hdet : ((LinearMap.toMatrix' F)^n - 1).det =
      LinearMap.det (e ∘ₗ ((L^n) - 1) ∘ₗ
        (e.symm : (Fin f.natDegree → ℤ) →ₗ[ℤ]
          ↥(Polynomial.degreeLT ℤ f.natDegree))) := by
    rw [hAsub, LinearMap.det_toMatrix', hHSub]
  rw [hdet, LinearMap.det_conj, hL, ← lprMulModLinear_sub f hf n,
    Polynomial.det_mulModLinear_eq_resultant]

/-- The integer lattice inside `Fin d → ℚ`. -/
private def lprLattice (d : ℕ) : AddSubgroup (Fin d → ℚ) :=
  AddMonoidHom.range ((Int.castAddHom ℚ).compLeft (Fin d))

/-- The rational torus. -/
private abbrev lprTorus (d : ℕ) : Type := (Fin d → ℚ) ⧸ (lprLattice d)

/-- Membership in the lattice means every coordinate is an integer cast. -/
private theorem lprMemLattice (d : ℕ) (v : Fin d → ℚ) :
    v ∈ lprLattice d ↔
      ∃ w : Fin d → ℤ, ∀ i, v i = (Int.castRingHom ℚ) (w i) := by
  rw [lprLattice, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, fun i => ?_⟩
    calc v i = ((Int.castAddHom ℚ).compLeft (Fin d)) w i := (congrFun hw i).symm
      _ = (Int.castRingHom ℚ) (w i) := rfl
  · rintro ⟨w, hw⟩
    exact ⟨w, funext fun i => (hw i).symm⟩

/-- An integer matrix sends lattice vectors to lattice vectors. -/
private theorem lprMatrixMemLattice (d : ℕ) (M : Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → ℚ) (hv : v ∈ lprLattice d) :
    Matrix.mulVecLin (M.map (Int.castRingHom ℚ)) v ∈ lprLattice d := by
  obtain ⟨w, hw⟩ := (lprMemLattice d v).mp hv
  refine (lprMemLattice d _).mpr ⟨M.mulVec w, fun i => ?_⟩
  have hvw : v = (Int.castRingHom ℚ) ∘ w := funext hw
  rw [Matrix.mulVecLin_apply, hvw]
  exact (RingHom.map_mulVec (Int.castRingHom ℚ) M w i).symm

/-- The toral endomorphism induced by an integer matrix. -/
private def lprTorusMap (d : ℕ) (M : Matrix (Fin d) (Fin d) ℤ) :
    lprTorus d →+ lprTorus d :=
  QuotientAddGroup.map _ _ (Matrix.mulVecLin (M.map (Int.castRingHom ℚ))).toAddMonoidHom
    (fun v hv => lprMatrixMemLattice d M v hv)

/-- The toral map acts on representatives by matrix-vector multiplication. -/
private theorem lprTorusMap_mk (d : ℕ) (M : Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → ℚ) :
    lprTorusMap d M (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (Matrix.mulVecLin (M.map (Int.castRingHom ℚ)) v) :=
  QuotientAddGroup.map_mk _ _ _ _ _

/-- Products go to compositions. -/
private theorem lprTorusMap_mul (d : ℕ) (M N : Matrix (Fin d) (Fin d) ℤ) :
    lprTorusMap d (M * N) = (lprTorusMap d M).comp (lprTorusMap d N) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [AddMonoidHom.comp_apply, lprTorusMap_mk, Matrix.map_mul,
    Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]

/-- The identity matrix gives the identity map. -/
private theorem lprTorusMap_one (d : ℕ) :
    lprTorusMap d 1 = AddMonoidHom.id (lprTorus d) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [lprTorusMap_mk, AddMonoidHom.id_apply]
  congr 1
  rw [Matrix.mulVecLin_apply]
  have hmap : (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.castRingHom ℚ) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [hmap]
  exact Matrix.one_mulVec v

/-- Differences go to differences. -/
private theorem lprTorusMap_sub (d : ℕ) (M N : Matrix (Fin d) (Fin d) ℤ) :
    lprTorusMap d (M - N) = lprTorusMap d M - lprTorusMap d N := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [lprTorusMap_mk, AddMonoidHom.sub_apply, lprTorusMap_mk, lprTorusMap_mk]
  congr 1
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  have hmap : (M - N).map (Int.castRingHom ℚ) =
      M.map (Int.castRingHom ℚ) - N.map (Int.castRingHom ℚ) := by
    ext i j
    simp [Matrix.map_apply]
  rw [hmap]
  exact Matrix.sub_mulVec _ _ v

/-- Iterates are given by matrix powers. -/
private theorem lprTorusMap_pow (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ)
    (x : lprTorus d) :
    ((lprTorusMap d A)^[n]) x = lprTorusMap d (A ^ n) x := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, lprTorusMap_one]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', lprTorusMap_mul,
      AddMonoidHom.comp_apply]

/-- Fixed points of the `n`-th iterate are the kernel at `A^n - 1`. -/
private theorem lprTorusMap_fixed (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ)
    (x : lprTorus d) :
    ((lprTorusMap d A)^[n]) x = x ↔
      x ∈ AddMonoidHom.ker (lprTorusMap d (A ^ n - 1)) := by
  rw [lprTorusMap_pow, AddMonoidHom.mem_ker, lprTorusMap_sub, AddMonoidHom.sub_apply,
    lprTorusMap_one, AddMonoidHom.id_apply, sub_eq_zero]

/-- The kernel is the integer vectors modulo the matrix range. -/
private noncomputable def lprKerEquiv (d : ℕ) (M : Matrix (Fin d) (Fin d) ℤ)
    (hdet : M.det ≠ 0) :
    ((Fin d → ℤ) ⧸ (LinearMap.range (Matrix.mulVecLin M)).toAddSubgroup) ≃+
      ↥(AddMonoidHom.ker (lprTorusMap d M)) := by
  classical
  set MQ : Matrix (Fin d) (Fin d) ℚ := M.map (Int.castRingHom ℚ) with hMQ
  have hmap : M.map (Int.castRingHom ℚ) = (Int.castRingHom ℚ).mapMatrix M := by
    ext i j
    rfl
  have hQdet : MQ.det ≠ 0 := by
    rw [hMQ, hmap, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  have hQunit : IsUnit MQ.det := isUnit_iff_ne_zero.mpr hQdet
  have hmul : MQ * MQ⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQunit
  have hmul' : MQ⁻¹ * MQ = 1 := Matrix.nonsing_inv_mul _ hQunit
  -- Cast commutes with matrix-vector multiplication.
  have hcast : ∀ v : Fin d → ℤ, MQ *ᵥ ((Int.castRingHom ℚ) ∘ v) =
      (Int.castRingHom ℚ) ∘ (M *ᵥ v) := by
    intro v
    funext i
    exact (RingHom.map_mulVec (Int.castRingHom ℚ) M v i).symm
  have hcastAdd : ∀ a b : Fin d → ℤ, (Int.castRingHom ℚ) ∘ (a + b) =
      ((Int.castRingHom ℚ) ∘ a) + ((Int.castRingHom ℚ) ∘ b) := by
    intro a b
    funext i
    simp
  have hcastZero : (Int.castRingHom ℚ) ∘ (0 : Fin d → ℤ) = 0 := by
    funext i
    simp
  -- The surjection from integer vectors onto the kernel.
  let ψ : (Fin d → ℤ) →+ ↥(AddMonoidHom.ker (lprTorusMap d M)) :=
    { toFun := fun z => ⟨QuotientAddGroup.mk (MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ z)),
        by
          rw [AddMonoidHom.mem_ker, lprTorusMap_mk]
          have hmulVec : MQ.mulVecLin (MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ z)) =
              (Int.castRingHom ℚ) ∘ z := by
            rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hmul,
              Matrix.one_mulVec]
          rw [hmulVec, QuotientAddGroup.eq_zero_iff]
          exact (lprMemLattice d _).mpr ⟨z, fun i => rfl⟩⟩,
      map_zero' := by
        apply Subtype.ext
        change QuotientAddGroup.mk (MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ (0 : Fin d → ℤ))) = 0
        rw [hcastZero, Matrix.mulVec_zero]
        exact QuotientAddGroup.mk_zero _,
      map_add' := by
        intro a b
        apply Subtype.ext
        change QuotientAddGroup.mk (MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ (a + b))) =
          QuotientAddGroup.mk (MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ a)) +
            QuotientAddGroup.mk (MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ b))
        rw [hcastAdd, Matrix.mulVec_add, QuotientAddGroup.mk_add] }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [AddMonoidHom.mem_ker, lprTorusMap_mk] at hx
    obtain ⟨z, hz⟩ := (lprMemLattice d _).mp
      ((QuotientAddGroup.eq_zero_iff _).mp hx)
    have hvv : MQ *ᵥ v = (Int.castRingHom ℚ) ∘ z := by
      rw [← Matrix.mulVecLin_apply]
      exact funext hz
    have hsol : MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ z) = v := by
      rw [← hvv, Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec]
    refine ⟨z, ?_⟩
    apply Subtype.ext
    change QuotientAddGroup.mk (MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ z)) =
      QuotientAddGroup.mk v
    rw [hsol]
  have hker : AddMonoidHom.ker ψ =
      (LinearMap.range (Matrix.mulVecLin M)).toAddSubgroup := by
    ext z
    simp only [AddMonoidHom.mem_ker]
    constructor
    · intro hz
      have h0 : QuotientAddGroup.mk (MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ z)) = 0 :=
        Subtype.ext_iff.mp hz
      obtain ⟨w, hw⟩ := (lprMemLattice d _).mp
        ((QuotientAddGroup.eq_zero_iff _).mp h0)
      have hfun : MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ z) = (Int.castRingHom ℚ) ∘ w :=
        funext hw
      have hzw : (Int.castRingHom ℚ) ∘ z = MQ *ᵥ ((Int.castRingHom ℚ) ∘ w) := by
        have h1 := congrArg (MQ *ᵥ ·) hfun
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at h1
        exact h1
      rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range]
      refine ⟨w, ?_⟩
      have h2 : (Int.castRingHom ℚ) ∘ (M *ᵥ w) = (Int.castRingHom ℚ) ∘ z := by
        rw [← hcast w]
        exact hzw.symm
      have h3 : M *ᵥ w = z := by
        funext i
        have hi := congrFun h2 i
        exact Int.cast_injective hi
      exact h3
    · intro hz
      rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range] at hz
      obtain ⟨w, hw⟩ := hz
      have hw' : M *ᵥ w = z := by
        rw [← Matrix.mulVecLin_apply]
        exact hw
      apply Subtype.ext
      change QuotientAddGroup.mk (MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ z)) = 0
      have h1 : MQ⁻¹ *ᵥ ((Int.castRingHom ℚ) ∘ z) = (Int.castRingHom ℚ) ∘ w := by
        rw [← hw', ← hcast w, Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec]
      rw [h1, QuotientAddGroup.eq_zero_iff]
      exact (lprMemLattice d _).mpr ⟨w, fun i => rfl⟩
  rw [← hker]
  exact QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj

/-- The integer quotient by the matrix range has card `|det|`. -/
private theorem lprRangeCard (d : ℕ) (M : Matrix (Fin d) (Fin d) ℤ)
    (hdet : M.det ≠ 0) :
    Nat.card ((Fin d → ℤ) ⧸ (LinearMap.range (Matrix.mulVecLin M)).toAddSubgroup) =
      M.det.natAbs := by
  classical
  have hmap : M.map (Int.castRingHom ℚ) = (Int.castRingHom ℚ).mapMatrix M := by
    ext i j
    rfl
  have hQdet : (M.map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [hmap, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  -- The integer matrix is injective, via injectivity over ℚ.
  have hQinj : Function.Injective (Matrix.mulVecLin (M.map (Int.castRingHom ℚ))) := by
    have hunit : IsUnit (M.map (Int.castRingHom ℚ)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hQdet)
    exact Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hcast : ∀ v : Fin d → ℤ,
      Matrix.mulVecLin (M.map (Int.castRingHom ℚ)) ((Int.castRingHom ℚ) ∘ v) =
        (Int.castRingHom ℚ) ∘ (Matrix.mulVecLin M v) := by
    intro v
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    funext i
    exact (RingHom.map_mulVec (Int.castRingHom ℚ) M v i).symm
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    intro a b hab
    have h2 : Matrix.mulVecLin (M.map (Int.castRingHom ℚ))
        ((Int.castRingHom ℚ) ∘ a) =
        Matrix.mulVecLin (M.map (Int.castRingHom ℚ))
          ((Int.castRingHom ℚ) ∘ b) := by
      rw [hcast a, hcast b, hab]
    have h3 := hQinj h2
    funext i
    have hi := congrFun h3 i
    exact Int.cast_injective hi
  -- The determinant computes the index.
  let e := LinearEquiv.ofInjective (Matrix.mulVecLin M) hinj
  have hcomp : (LinearMap.range (Matrix.mulVecLin M)).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (e : (Fin d → ℤ) →+
        ↥(LinearMap.range (Matrix.mulVecLin M))) = Matrix.mulVecLin M := by
    apply LinearMap.ext
    intro v
    rfl
  have htol : Matrix.mulVecLin M = Matrix.toLin' M := by
    apply LinearMap.ext
    intro v
    rfl
  have hdet2 : LinearMap.det ((LinearMap.range (Matrix.mulVecLin M)).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (e : (Fin d → ℤ) →+
        ↥(LinearMap.range (Matrix.mulVecLin M)))) = M.det := by
    rw [hcomp, htol, LinearMap.det_toLin']
  have hcard := Submodule.natAbs_det_equiv (LinearMap.range (Matrix.mulVecLin M)) e
  rw [hdet2] at hcard
  exact hcard.symm

/-- Fixed points of a toral endomorphism are counted by `|det|`. -/
private theorem lprTorusMapKerCard (d : ℕ) (M : Matrix (Fin d) (Fin d) ℤ)
    (hdet : M.det ≠ 0) :
    ∃ (_ : Finite ↥(AddMonoidHom.ker (lprTorusMap d M))),
      Nat.card ↥(AddMonoidHom.ker (lprTorusMap d M)) = M.det.natAbs := by
  have hcard : Nat.card ↥(AddMonoidHom.ker (lprTorusMap d M)) = M.det.natAbs := by
    rw [← lprRangeCard d M hdet]
    exact (Nat.card_congr (lprKerEquiv d M hdet).toEquiv).symm
  exact ⟨Nat.finite_of_card_ne_zero
    (by rw [hcard]; exact Int.natAbs_ne_zero.mpr hdet), hcard⟩

/-- Card of the `p`-primary component of a finite abelian group. -/
private theorem lprCardAddPrimaryComponent (K : Type*) [AddCommGroup K] [Finite K]
    (p : ℕ) [Fact p.Prime] :
    Nat.card (AddCommGroup.primaryComponent K p) = p ^ padicValNat p (Nat.card K) := by
  classical
  have hprime : Nat.Prime p := Fact.out
  -- Work multiplicatively.
  set G := Multiplicative K with hG
  have hfinP : Finite ↥(CommGroup.primaryComponent G p) :=
    Finite.of_injective (fun x => (x : G)) Subtype.coe_injective
  have := hfinP
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  -- Every element of the Sylow subgroup has `p`-power order.
  have hle : P.toSubgroup ≤ CommGroup.primaryComponent G p := by
    intro g hg
    rw [CommGroup.mem_primaryComponent_iff_orderOf]
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp P.isPGroup' ⟨g, hg⟩
    exact ⟨k, (Subgroup.orderOf_coe (⟨g, hg⟩ : ↥P.toSubgroup)).trans hk⟩
  -- The primary component is a `p`-group, so its card is a prime power.
  obtain ⟨m, hm⟩ : ∃ n : ℕ, Nat.card ↥(CommGroup.primaryComponent G p) = p ^ n :=
    IsPGroup.iff_card.mp (CommGroup.primaryComponent.isPGroup (G := G))
  have hcardG : Nat.card G ≠ 0 := ne_of_gt (Nat.card_pos (α := G))
  have hle2 : m ≤ (Nat.card G).factorization p := by
    have hdvd : p ^ m ∣ Nat.card G := hm ▸ Subgroup.card_subgroup_dvd_card _
    exact (hprime.pow_dvd_iff_le_factorization hcardG).mp hdvd
  have hPcard : Nat.card ↥(P : Subgroup G) = p ^ (Nat.card G).factorization p :=
    Sylow.card_eq_multiplicity P
  have hPS : (P : Subgroup G) = CommGroup.primaryComponent G p := by
    have hle' : (P : Subgroup G) ≤ CommGroup.primaryComponent G p := hle
    apply Subgroup.eq_of_le_of_card_ge hle'
    rw [hPcard, hm]
    exact pow_le_pow_right₀ hprime.one_lt.le hle2
  -- Hence the multiplicative card formula.
  have hmult : Nat.card ↥(CommGroup.primaryComponent G p) =
      p ^ padicValNat p (Nat.card G) := by
    rw [← hPS, hPcard, Nat.factorization_def _ hprime, Nat.padicValNat_def]
  -- Transfer back to the additive primary component.
  let e : ↥(AddCommGroup.primaryComponent K p) ≃
      ↥(CommGroup.primaryComponent (Multiplicative K) p) :=
    { toFun := fun x => ⟨Multiplicative.ofAdd x.1, by
          obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp x.2
          refine CommGroup.mem_primaryComponent.mpr ⟨k, ?_⟩
          rw [← ofAdd_nsmul, hk, ofAdd_zero]⟩,
      invFun := fun y => ⟨Multiplicative.toAdd y.1, by
          obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp y.2
          refine AddCommGroup.mem_primaryComponent.mpr ⟨k, ?_⟩
          rw [← toAdd_pow, hk, toAdd_one]⟩,
      left_inv := fun x => Subtype.ext (toAdd_ofAdd x.1),
      right_inv := fun y => Subtype.ext (ofAdd_toAdd y.1) }
  rw [Nat.card_congr e]
  exact hmult

/-- Denominators of reciprocal-prime sums divide the product. -/
private theorem lprDenSumInvDvd (S : Finset ℕ) :
    (∑ q ∈ S, (1 : ℚ) / (q : ℚ)).den ∣ ∏ q ∈ S, q := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s hmem ih =>
    rw [Finset.sum_insert hmem, Finset.prod_insert hmem]
    refine (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul ?_ ih)
    rw [one_div, Rat.inv_natCast_den]
    by_cases ha0 : a = 0
    · rw [ite_eq_left ha0]
      exact one_dvd _
    · rw [ite_eq_right ha0]

/-- Von Staudt--Clausen in valuation form. -/
private theorem lprPadicDenBernoulli (n : ℕ) (hn : 0 < n) (p : ℕ) [Fact p.Prime] :
    padicValNat p ((bernoulli (2 * n)).den) = if (p - 1) ∣ 2 * n then 1 else 0 := by
  have hprime : Nat.Prime p := Fact.out
  by_cases h : (p - 1) ∣ 2 * n
  · rw [ite_eq_left h]
    have hdvd := Bernoulli.dvd_den_bernoulli hn h
    have hnsq := Bernoulli.not_sq_dvd_den_bernoulli hn h
    have hden : (bernoulli (2 * n)).den ≠ 0 := Rat.den_nz _
    have hge : 1 ≤ padicValNat p ((bernoulli (2 * n)).den) := by
      have h1 : p ^ 1 ∣ (bernoulli (2 * n)).den := by
        rwa [pow_one]
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hden).mp h1
    have hle : padicValNat p ((bernoulli (2 * n)).den) ≤ 1 := by
      by_contra hc
      have hc' : 1 < padicValNat p ((bernoulli (2 * n)).den) := not_le.mp hc
      have h2 : p ^ 2 ∣ (bernoulli (2 * n)).den :=
        ((pow_dvd_pow p (show 2 ≤ padicValNat p ((bernoulli (2 * n)).den) by omega)).trans
          (Nat.padicValNat_def ▸ pow_multiplicity_dvd _ _))
      exact hnsq h2
    omega
  · rw [ite_eq_right h]
    rw [Nat.padicValNat_def]
    apply multiplicity_eq_zero_of_not_dvd
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen n
    have hB : bernoulli (2 * n) = (z : ℚ) -
        ∑ p ∈ Finset.range (2 * n + 2) with p.Prime ∧ (p - 1) ∣ 2 * n,
          (1 : ℚ) / p :=
      eq_sub_iff_add_eq.mpr hz.symm
    have hdenB : (bernoulli (2 * n)).den ∣
        (∑ p ∈ Finset.range (2 * n + 2) with p.Prime ∧ (p - 1) ∣ 2 * n,
          (1 : ℚ) / p).den := by
      rw [hB]
      refine (Rat.sub_den_dvd _ _).trans ?_
      simp
    have hdiv : (bernoulli (2 * n)).den ∣
        ∏ p ∈ Finset.range (2 * n + 2) with p.Prime ∧ (p - 1) ∣ 2 * n, p :=
      hdenB.trans (lprDenSumInvDvd _)
    intro hpdvd
    obtain ⟨q, hqS, hqdvd⟩ :=
      ((Nat.Prime.prime hprime).dvd_finsetProd_iff _).mp (dvd_trans hpdvd hdiv)
    obtain ⟨-, hqprime, hqdiv⟩ := Finset.mem_filter.mp hqS
    have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hprime hqprime).mp hqdvd
    subst hEq
    exact h hqdiv

/-- Realizability only depends on values at positive indices. -/
private theorem lprRealizable_congr {u v : ℕ → ℕ} (h : ∀ n : ℕ, 0 < n → u n = v n)
    (hu : IsRealizable u) : IsRealizable v := by
  obtain ⟨X, T, hT⟩ := hu
  refine ⟨X, T, fun n hn => ?_⟩
  obtain ⟨hfin, hcard⟩ := hT n hn
  exact ⟨hfin, hcard.trans (h n hn)⟩

/-- The Bernoulli orbit-length parameter. -/
private theorem lprBernParam (p : ℕ) (hp : Nat.Prime p) :
    ∃ k : ℕ, 1 ≤ k ∧ k ∣ p - 1 ∧ ∀ n : ℕ, (p - 1) ∣ 2 * n ↔ k ∣ n := by
  by_cases heq : p = 2
  · refine ⟨1, le_rfl, ?_, fun n => ?_⟩
    · subst heq
      decide
    · subst heq
      rw [show (2 : ℕ) - 1 = 1 from rfl]
      exact iff_of_true (one_dvd _) (one_dvd _)
  · obtain ⟨m, hm⟩ := hp.odd_of_ne_two heq
    have h2 := hp.two_le
    have h3 : 3 ≤ p := by omega
    have hpm : p - 1 = 2 * m := by omega
    have e : (2 * m) / 2 = m := by omega
    have em : (p - 1) / 2 = m := by rw [hpm]; exact e
    refine ⟨(p - 1) / 2, by omega, ?_, fun n => ?_⟩
    · rw [em, hpm]
      exact ⟨2, by ring⟩
    · rw [em, hpm]
      exact Nat.mul_dvd_mul_iff_left two_pos

/-- Bernoulli denominators are locally realizable at every prime. -/
private theorem lprBernoulliLocal (p : ℕ) (hp : Nat.Prime p) :
    IsRealizable (primePowerPart (fun n => (bernoulli (2 * n)).den) p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk1, hkdvd, hkiff⟩ := lprBernParam p hp
  let c : ℕ → ℕ :=
    fun m => (if m = 1 then 1 else 0) + (if m = k then (p - 1) / k else 0)
  have hsum : ∀ n : ℕ, 0 < n → (∑ m ∈ Nat.divisors n, m * c m) =
      primePowerPart (fun n => (bernoulli (2 * n)).den) p n := by
    intro n hn
    have hS1 : ∑ m ∈ Nat.divisors n, m * (if m = 1 then 1 else 0) = 1 := by
      have e1 : ∀ m : ℕ, m * (if m = 1 then 1 else 0) = (if m = 1 then m else 0) := by
        intro m
        by_cases hm : m = 1 <;> simp [hm]
      have hmem1 : (1 : ℕ) ∈ Nat.divisors n :=
        Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩
      rw [Finset.sum_congr rfl (fun m _ => e1 m), Finset.sum_ite_eq',
        ite_eq_left hmem1]
    have hS2 : ∑ m ∈ Nat.divisors n, m * (if m = k then (p - 1) / k else 0) =
        (if k ∣ n then p - 1 else 0) := by
      have e2 : ∀ m : ℕ, m * (if m = k then (p - 1) / k else 0) =
          (if m = k then m * ((p - 1) / k) else 0) := by
        intro m
        by_cases hm : m = k <;> simp [hm]
      rw [Finset.sum_congr rfl (fun m _ => e2 m), Finset.sum_ite_eq']
      by_cases hk : k ∈ Nat.divisors n
      · rw [ite_eq_left hk]
        have hkd : k ∣ n := (Nat.mem_divisors.mp hk).1
        rw [ite_eq_left hkd]
        exact Nat.mul_div_cancel' hkdvd
      · rw [ite_eq_right hk]
        have hkn : ¬ k ∣ n := fun hd => hk (Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)
        rw [ite_eq_right hkn]
    have hsplit : ∀ m ∈ Nat.divisors n, m * c m =
        (m * (if m = 1 then 1 else 0)) + (m * (if m = k then (p - 1) / k else 0)) := by
      intro m _
      change m * ((if m = 1 then (1 : ℕ) else 0) + (if m = k then (p - 1) / k else 0)) = _
      rw [mul_add]
    have hBne : (fun n => (bernoulli (2 * n)).den) n ≠ 0 := Rat.den_nz _
    have hval : padicValNat p ((fun n => (bernoulli (2 * n)).den) n) =
        (if (p - 1) ∣ 2 * n then 1 else 0) := lprPadicDenBernoulli n hn p
    have hPP : primePowerPart (fun n => (bernoulli (2 * n)).den) p n =
        (if (p - 1) ∣ 2 * n then p else 1) := by
      change (if (fun n => (bernoulli (2 * n)).den) n = 0 then (0 : ℕ)
        else p ^ padicValNat p ((fun n => (bernoulli (2 * n)).den) n)) = _
      rw [ite_eq_right hBne, hval]
      by_cases hh : (p - 1) ∣ 2 * n <;> simp [hh]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hS1, hS2, hPP]
    by_cases hkn : k ∣ n
    · rw [ite_eq_left hkn, ite_eq_left ((hkiff n).mpr hkn)]
      have h1p := hp.one_lt
      omega
    · rw [ite_eq_right hkn, ite_eq_right (fun h => hkn ((hkiff n).mp h))]
  exact lprRealizable_congr hsum (lprRealizable_divisor_sum c)

/-- The toral map preserves the `p`-primary component. -/
private theorem lprPrimaryPres (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ) (p : ℕ)
    (x : lprTorus d) (hx : x ∈ AddCommGroup.primaryComponent (lprTorus d) p) :
    lprTorusMap d A x ∈ AddCommGroup.primaryComponent (lprTorus d) p := by
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hx
  refine AddCommGroup.mem_primaryComponent.mpr ⟨k, ?_⟩
  rw [← map_nsmul, hk, map_zero]

/-- The toral map restricted to the `p`-primary component. -/
private def lprPrimaryMap (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ) (p : ℕ) :
    ↥(AddCommGroup.primaryComponent (lprTorus d) p) →
      ↥(AddCommGroup.primaryComponent (lprTorus d) p) :=
  fun x => ⟨lprTorusMap d A x.1, lprPrimaryPres d A p x.1 x.2⟩

/-- Lehmer--Pierce is locally realizable at every prime. -/
private theorem lprLocalRealizable (f : Polynomial ℤ) (hf : f.Monic)
    (hres : ∀ n : ℕ, 0 < n → Polynomial.resultant f (Polynomial.X ^ n - 1) ≠ 0)
    (p : ℕ) (hp : Nat.Prime p) :
    IsRealizable
      (primePowerPart (fun n => Int.natAbs (Polynomial.resultant f (Polynomial.X ^ n - 1))) p) := by
  classical
  obtain ⟨A, hA⟩ := lprExistsMatrix f hf
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨↥(AddCommGroup.primaryComponent (lprTorus f.natDegree) p),
    lprPrimaryMap f.natDegree A p, fun n hn => ?_⟩
  have hdetn : (A ^ n - 1).det ≠ 0 := by
    rw [hA n]
    exact hres n hn
  obtain ⟨hfinK, hcardK⟩ :=
    lprTorusMapKerCard f.natDegree (A ^ n - 1) hdetn
  rw [hA n] at hcardK
  -- Iterates of the restriction are restrictions of iterates.
  have hiter : ∀ (k : ℕ)
      (x : ↥(AddCommGroup.primaryComponent (lprTorus f.natDegree) p)),
      (((lprPrimaryMap f.natDegree A p)^[k]) x).1 =
        ((lprTorusMap f.natDegree A)^[k]) (x.1) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (lprTorusMap f.natDegree A) (ih x)
  -- Primary membership transfers across the kernel subtype.
  have hprim : ∀ y : ↥(AddMonoidHom.ker (lprTorusMap f.natDegree (A ^ n - 1))),
      y ∈ AddCommGroup.primaryComponent
        ↥(AddMonoidHom.ker (lprTorusMap f.natDegree (A ^ n - 1))) p ↔
        (y.1 : lprTorus f.natDegree) ∈
          AddCommGroup.primaryComponent (lprTorus f.natDegree) p := by
    intro y
    simp only [AddCommGroup.mem_primaryComponent]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hco : ((p ^ k • y :
          ↥(AddMonoidHom.ker (lprTorusMap f.natDegree (A ^ n - 1)))) :
          lprTorus f.natDegree) = 0 := by
        rw [hk]
        rfl
      rw [AddSubgroup.coe_nsmul] at hco
      exact hco
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply Subtype.ext
      change ((p ^ k • y :
          ↥(AddMonoidHom.ker (lprTorusMap f.natDegree (A ^ n - 1)))) :
          lprTorus f.natDegree) = _
      rw [AddSubgroup.coe_nsmul]
      exact hk
  -- Fixed points are the primary component of the kernel.
  let eFix : {x : ↥(AddCommGroup.primaryComponent (lprTorus f.natDegree) p) //
      ((lprPrimaryMap f.natDegree A p)^[n]) x = x} ≃
      ↥(AddCommGroup.primaryComponent
        ↥(AddMonoidHom.ker (lprTorusMap f.natDegree (A ^ n - 1))) p) :=
    { toFun := fun X => ⟨⟨X.1.1, by
          have hfx : ((lprPrimaryMap f.natDegree A p)^[n]) X.1 = X.1 := X.2
          have hfxv := congrArg Subtype.val hfx
          rw [hiter] at hfxv
          exact (lprTorusMap_fixed _ A n _).mp hfxv⟩,
        (hprim _).mpr X.1.2⟩,
      invFun := fun Y => ⟨⟨Y.1.1, (hprim _).mp Y.2⟩, by
          apply Subtype.ext
          simp only [hiter]
          exact (lprTorusMap_fixed _ A n _).mpr Y.1.2⟩,
      left_inv := fun Y => by
        cases Y with
        | mk Y hY =>
          cases Y with
          | mk y hy =>
            rfl,
      right_inv := fun X => by
        cases X with
        | mk x hx =>
          cases x with
          | mk x hx2 =>
            rfl }
  have hcardFix : Nat.card {x : ↥(AddCommGroup.primaryComponent
      (lprTorus f.natDegree) p) //
      ((lprPrimaryMap f.natDegree A p)^[n]) x = x} =
      p ^ padicValNat p (Nat.card
        ↥(AddMonoidHom.ker (lprTorusMap f.natDegree (A ^ n - 1)))) := by
    rw [Nat.card_congr eFix, lprCardAddPrimaryComponent]
  have hLPne : (fun n => Int.natAbs (Polynomial.resultant f (Polynomial.X ^ n - 1))) n ≠ 0 :=
    Int.natAbs_ne_zero.mpr (hres n hn)
  have hLPeq : (fun n => Int.natAbs (Polynomial.resultant f (Polynomial.X ^ n - 1))) n =
      Nat.card ↥(AddMonoidHom.ker (lprTorusMap f.natDegree (A ^ n - 1))) :=
    hcardK.symm
  have hPP : primePowerPart
      (fun n => Int.natAbs (Polynomial.resultant f (Polynomial.X ^ n - 1))) p n =
      p ^ padicValNat p (Nat.card
        ↥(AddMonoidHom.ker (lprTorusMap f.natDegree (A ^ n - 1)))) := by
    change (if (fun n => Int.natAbs (Polynomial.resultant f (Polynomial.X ^ n - 1))) n = 0
      then (0 : ℕ)
      else p ^ padicValNat p
        ((fun n => Int.natAbs (Polynomial.resultant f (Polynomial.X ^ n - 1))) n)) = _
    rw [ite_eq_right hLPne, hLPeq]
  refine ⟨Nat.finite_of_card_ne_zero
    (by rw [hcardFix]; exact pow_ne_zero _ hp.ne_zero), ?_⟩
  rw [hPP, hcardFix]

/-- A prime `≡ ±1 mod 5` divides `F_{p-1}`, via quadratic reciprocity. -/
private theorem lprPrimeDvdFibPred (p : ℕ) (hp : Nat.Prime p)
    (h5 : p % 5 = 1 ∨ p % 5 = 4) : p ∣ Nat.fib (p - 1) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hp5 : p ≠ 5 := by
    rintro rfl
    omega
  have hp2lt : 2 < p := by
    have h2 := hp.two_le
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrec :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2
  simp only [Nat.cast_ofNat] at hrec
  have ha0 : ((p : ℕ) : ZMod 5) ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ p := (ZMod.natCast_eq_zero_iff p 5).mp h0
    have heq : 5 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hdvd
    exact hp5 heq.symm
  have hsq : IsSquare ((p : ℕ) : ZMod 5) := by
    have hcast : ((p : ℕ) : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) :=
      (ZMod.natCast_mod p 5).symm
    rcases h5 with h | h
    · rw [hcast, h]
      exact ⟨(1 : ZMod 5), by simp⟩
    · rw [hcast, h]
      exact ⟨(2 : ZMod 5), by norm_num⟩
  have hleg : legendreSym p 5 = 1 :=
    hrec.trans ((legendreSym.eq_one_iff' 5 ha0).mpr hsq)
  have hdiv := fib_prime_dvd_fib_of_legendre_sub p hp5 hp2lt
  simpa [hleg] using hdiv

/-- Fibonacci lifting-the-exponent for an odd prime. -/
private theorem lprFibLTE (p k : ℕ) (hp : Nat.Prime p) (hpodd : Odd p)
    (hk : 1 ≤ k) (hdiv : p ∣ Nat.fib k) (j : ℕ) (hj : 1 ≤ j) :
    padicValNat p (Nat.fib (j * k)) =
      padicValNat p (Nat.fib k) + padicValNat p j := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬Odd (2 : ℕ)) hpodd
  rw [mul_comm j k]
  exact padicValNat_fib_mul p hp2 k hk hdiv j hj

/-- Rank of apparition and the `p`-part formula for Fibonacci. -/
private theorem lprFibApparition (p : ℕ) (hp : Nat.Prime p)
    (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ r e : ℕ, 2 ≤ r ∧ r ∣ p - 1 ∧ ¬ p ∣ r ∧ 1 ≤ e ∧
      ∀ n : ℕ, 0 < n → padicValNat p (Nat.fib n) =
        (if r ∣ n then e + padicValNat p n else 0) := by
  have hp2 := hp.two_le
  have hp2ne : p ≠ 2 := by
    rintro rfl
    omega
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2ne
    · exact Nat.odd_iff.mpr h
  have : Fact p.Prime := ⟨hp⟩
  have hpred : 0 < p - 1 := by omega
  have hex : ∃ k, 0 < k ∧ p ∣ Nat.fib k :=
    ⟨p - 1, hpred, lprPrimeDvdFibPred p hp h5⟩
  set r := Nat.find hex
  have hr1 : 0 < r := (Nat.find_spec hex).1
  have hrdiv : p ∣ Nat.fib r := (Nat.find_spec hex).2
  have hr1ne : r ≠ 1 := by
    intro h
    rw [h, Nat.fib_one] at hrdiv
    exact hp.not_dvd_one hrdiv
  have hr2 : 2 ≤ r := by omega
  have hdiv_iff : ∀ n : ℕ, 0 < n → (p ∣ Nat.fib n ↔ r ∣ n) := by
    intro n hn
    constructor
    · intro hpn
      have hg1 : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_left r hn
      have hfibg : Nat.fib (Nat.gcd n r) =
          Nat.gcd (Nat.fib n) (Nat.fib r) :=
        Nat.fib_gcd n r
      have hpg : p ∣ Nat.fib (Nat.gcd n r) := by
        rw [hfibg]
        exact Nat.dvd_gcd hpn hrdiv
      have hgr : r ≤ Nat.gcd n r := Nat.find_min' hex ⟨hg1, hpg⟩
      have hle : Nat.gcd n r ≤ r :=
        Nat.le_of_dvd hr1 (Nat.gcd_dvd_right n r)
      have heq : Nat.gcd n r = r := le_antisymm hle hgr
      rw [← heq]
      exact Nat.gcd_dvd_left n r
    · intro hrn
      exact hrdiv.trans (Nat.fib_dvd _ _ hrn)
  have hrdvd : r ∣ p - 1 :=
    (hdiv_iff (p - 1) hpred).mp (lprPrimeDvdFibPred p hp h5)
  have hrlt : r < p := by
    have hle := Nat.le_of_dvd hpred hrdvd
    omega
  have hpr : ¬ p ∣ r := by
    intro h
    have hle := Nat.le_of_dvd hr1 h
    omega
  have hne : Nat.fib r ≠ 0 := (Nat.fib_pos.mpr hr1).ne'
  have he1 : 1 ≤ padicValNat p (Nat.fib r) :=
    Nat.padicValNat_def ▸ (multiplicity_dvd_iff_le (p := p) hne).mp (by simpa using hrdiv)
  have hval : ∀ n : ℕ, 0 < n → padicValNat p (Nat.fib n) =
      (if r ∣ n then padicValNat p (Nat.fib r) + padicValNat p n else 0) := by
    intro n hn
    by_cases hrn : r ∣ n
    · rw [ite_eq_left hrn]
      obtain ⟨t, rfl⟩ := hrn
      have ht0 : t ≠ 0 := by
        intro h
        rw [h, mul_zero] at hn
        exact absurd hn (lt_irrefl 0)
      have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have h := lprFibLTE p r hp hpodd (by omega : 1 ≤ r) hrdiv t ht1
      rw [mul_comm t r] at h
      rw [h]
      congr 1
      simp only [Nat.padicValNat_def]
      rw [Nat.multiplicity_mul (p := p) hr1.ne' ht0,
        multiplicity_eq_zero_of_not_dvd hpr, zero_add]
    · rw [ite_eq_right hrn, Nat.padicValNat_def]
      apply multiplicity_eq_zero_of_not_dvd
      intro hpn
      exact hrn ((hdiv_iff n hn).mp hpn)
  exact ⟨r, _, hr2, hrdvd, hpr, he1, hval⟩

/-- The geometric tail sum `∑_{j=1}^{v} p^{e+j-1} (p-1) = p^{e+v} - p^e`. -/
private theorem lprGeomFib (p e v : ℕ) (hp2 : 2 ≤ p) (he : 1 ≤ e) :
    ∑ j ∈ Finset.Icc 1 v, p ^ (e + j - 1) * (p - 1) = p ^ (e + v) - p ^ e := by
  induction v with
  | zero =>
    rw [show Finset.Icc 1 (0 : ℕ) = ∅ from by decide, Finset.sum_empty, add_zero]
    omega
  | succ v ih =>
    have estep : (∑ j ∈ Finset.Icc 1 (v + 1), p ^ (e + j - 1) * (p - 1)) =
        (∑ j ∈ Finset.Icc 1 v, p ^ (e + j - 1) * (p - 1)) +
        p ^ (e + (v + 1) - 1) * (p - 1) :=
      Finset.sum_Icc_succ_top (show (1 : ℕ) ≤ v + 1 from by omega)
        (fun j => p ^ (e + j - 1) * (p - 1))
    rw [estep, ih, show e + (v + 1) - 1 = e + v from by omega,
      show e + (v + 1) = (e + v) + 1 from by omega, pow_succ]
    have hexpand : p ^ (e + v) * (p - 1) = p ^ (e + v) * p - p ^ (e + v) := by
      rw [mul_tsub, mul_one]
    rw [hexpand]
    have g1 : 1 ≤ p ^ (e + v) := one_le_pow₀ (by omega : (1 : ℕ) ≤ p)
    have g2 : p ^ e ≤ p ^ (e + v) :=
      pow_le_pow_right₀ (by omega : (1 : ℕ) ≤ p) (by omega : e ≤ e + v)
    have g3 : p ^ (e + v) ≤ p ^ (e + v) * p :=
      le_mul_of_one_le_right (Nat.zero_le _) (by omega : (1 : ℕ) ≤ p)
    omega

/-- Fibonacci is locally realizable at primes `≡ ±1 mod 5`. -/
private theorem lprFibLocal (p : ℕ) (hp : Nat.Prime p)
    (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    IsRealizable (primePowerPart Nat.fib p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, e, hr2, hrdvd, hpr, he1, hval⟩ := lprFibApparition p hp h5
  set D2 := (p ^ e - 1) / r
  set D3 := (p ^ (e - 1) * (p - 1)) / r
  have hr_dvd_e : r ∣ p ^ e - 1 := hrdvd.trans (Nat.sub_one_dvd_pow_sub_one p e)
  have hr_dvd_3 : r ∣ p ^ (e - 1) * (p - 1) := hrdvd.trans (dvd_mul_left _ _)
  have hD2mul : r * D2 = p ^ e - 1 := by
    rw [mul_comm r D2]
    exact Nat.div_mul_cancel hr_dvd_e
  have hD3mul : r * D3 = p ^ (e - 1) * (p - 1) := by
    rw [mul_comm r D3]
    exact Nat.div_mul_cancel hr_dvd_3
  let c : ℕ → ℕ := fun m =>
    (if m = 1 then 1 else 0) + (if m = r then D2 else 0) +
      (if ∃ j, 1 ≤ j ∧ m = r * p ^ j then D3 else 0)
  have hsum : ∀ n : ℕ, 0 < n → (∑ m ∈ Nat.divisors n, m * c m) =
      primePowerPart Nat.fib p n := by
    intro n hn
    have hS1 : ∑ m ∈ Nat.divisors n, m * (if m = 1 then 1 else 0) = 1 := by
      have e1 : ∀ m : ℕ, m * (if m = 1 then 1 else 0) =
          (if m = 1 then m else 0) := by
        intro m
        by_cases hm : m = 1 <;> simp [hm]
      have hmem1 : (1 : ℕ) ∈ Nat.divisors n :=
        Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩
      rw [Finset.sum_congr rfl (fun m _ => e1 m), Finset.sum_ite_eq',
        ite_eq_left hmem1]
    have hS2 : ∑ m ∈ Nat.divisors n, m * (if m = r then D2 else 0) =
        (if r ∣ n then p ^ e - 1 else 0) := by
      have e2 : ∀ m : ℕ, m * (if m = r then D2 else 0) =
          (if m = r then m * D2 else 0) := by
        intro m
        by_cases hm : m = r <;> simp [hm]
      rw [Finset.sum_congr rfl (fun m _ => e2 m), Finset.sum_ite_eq']
      by_cases hrn : r ∣ n
      · have hmem : r ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hrn, hn.ne'⟩
        rw [ite_eq_left hmem, ite_eq_left hrn]
        exact hD2mul
      · have hmem : r ∉ Nat.divisors n :=
          fun h => hrn (Nat.mem_divisors.mp h).1
        rw [ite_eq_right hmem, ite_eq_right hrn]
    have hinj : ∀ a ∈ Finset.Icc 1 (padicValNat p n),
        ∀ b ∈ Finset.Icc 1 (padicValNat p n),
        r * p ^ a = r * p ^ b → a = b := by
      intro a _ b _ hab
      have hpp : p ^ a = p ^ b := mul_left_cancel₀ (by omega : r ≠ 0) hab
      exact Nat.pow_right_injective (by have h2 := hp.two_le; omega : 2 ≤ p) hpp
    have hterm : ∀ j ∈ Finset.Icc 1 (padicValNat p n),
        (r * p ^ j) * D3 = p ^ (e + j - 1) * (p - 1) := by
      intro j _
      calc (r * p ^ j) * D3 = p ^ j * (r * D3) := by ring
        _ = p ^ j * (p ^ (e - 1) * (p - 1)) := by rw [hD3mul]
        _ = p ^ (e + j - 1) * (p - 1) := by
          have hexp : j + (e - 1) = e + j - 1 := by omega
          rw [← mul_assoc, ← pow_add, hexp]
    have hfilter : r ∣ n →
        (Nat.divisors n).filter (fun m => ∃ j, 1 ≤ j ∧ m = r * p ^ j) =
          (Finset.Icc 1 (padicValNat p n)).image (fun j => r * p ^ j) := by
      intro hrn
      ext m
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨hmem, j, hj1, rfl⟩
        have hmem' : r * p ^ j ∣ n := (Nat.mem_divisors.mp hmem).1
        have hpj : p ^ j ∣ n := (dvd_mul_left _ _).trans hmem'
        have hjv : j ≤ padicValNat p n :=
          Nat.padicValNat_def ▸ (multiplicity_dvd_iff_le (p := p) hn.ne').mp hpj
        exact ⟨j, ⟨hj1, hjv⟩, rfl⟩
      · rintro ⟨j, ⟨hj1, hjv⟩, rfl⟩
        have hpj : p ^ j ∣ n :=
          (multiplicity_dvd_iff_le (p := p) hn.ne').mpr (Nat.padicValNat_def ▸ hjv)
        have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hpr
        have hrd : r * p ^ j ∣ n :=
          (hcop.symm.pow_right j).mul_dvd_of_dvd_of_dvd hrn hpj
        exact ⟨Nat.mem_divisors.mpr ⟨hrd, hn.ne'⟩, j, hj1, rfl⟩
    have hempty : ¬ r ∣ n →
        (Nat.divisors n).filter (fun m => ∃ j, 1 ≤ j ∧ m = r * p ^ j) = ∅ := by
      intro hrn
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨hmem, j, hj1, hm2⟩ := hm
      subst hm2
      exact absurd ((dvd_mul_right r (p ^ j)).trans
        (Nat.mem_divisors.mp hmem).1) hrn
    have hS3 : ∑ m ∈ Nat.divisors n, m *
        (if ∃ j, 1 ≤ j ∧ m = r * p ^ j then D3 else 0) =
        (if r ∣ n then p ^ (e + padicValNat p n) - p ^ e else 0) := by
      have e3 : ∀ m : ℕ, m * (if ∃ j, 1 ≤ j ∧ m = r * p ^ j then D3 else 0) =
          (if ∃ j, 1 ≤ j ∧ m = r * p ^ j then m * D3 else 0) := by
        intro m
        by_cases hm : ∃ j, 1 ≤ j ∧ m = r * p ^ j <;> simp [hm]
      rw [Finset.sum_congr rfl (fun m _ => e3 m), ← Finset.sum_filter]
      by_cases hrn : r ∣ n
      · rw [ite_eq_left hrn, hfilter hrn, Finset.sum_image hinj,
          Finset.sum_congr rfl hterm, lprGeomFib p e _ hp.two_le he1]
      · rw [hempty hrn, Finset.sum_empty, ite_eq_right hrn]
    have hfib0 : Nat.fib n ≠ 0 := (Nat.fib_pos.mpr hn).ne'
    have hPP : primePowerPart Nat.fib p n = p ^ padicValNat p (Nat.fib n) := by
      change (if Nat.fib n = 0 then (0 : ℕ)
        else p ^ padicValNat p (Nat.fib n)) = _
      rw [ite_eq_right hfib0]
    have hsplit : ∀ m ∈ Nat.divisors n, m * c m =
        ((m * (if m = 1 then 1 else 0)) + (m * (if m = r then D2 else 0))) +
        (m * (if ∃ j, 1 ≤ j ∧ m = r * p ^ j then D3 else 0)) := by
      intro m _
      change m * ((if m = 1 then 1 else 0) + (if m = r then D2 else 0) +
        (if ∃ j, 1 ≤ j ∧ m = r * p ^ j then D3 else 0)) = _
      rw [mul_add, mul_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hS1, hS2, hS3, hPP, hval n hn]
    by_cases hrn : r ∣ n
    · rw [ite_eq_left hrn, ite_eq_left hrn, ite_eq_left hrn]
      have g1 : 1 ≤ p ^ e := one_le_pow₀ (by omega : (1 : ℕ) ≤ p)
      have g2 : p ^ e ≤ p ^ (e + padicValNat p n) :=
        pow_le_pow_right₀ (by omega : (1 : ℕ) ≤ p)
          (by omega : e ≤ e + padicValNat p n)
      omega
    · rw [ite_eq_right hrn, ite_eq_right hrn, ite_eq_right hrn, pow_zero]
      omega
  exact lprRealizable_congr hsum (lprRealizable_divisor_sum c)

/-- Global realizability from local realizability at every prime. -/
public theorem isRealizable_of_forall_isLocallyRealizableAt (u : ℕ → ℕ)
    (hu : ∀ n : ℕ, 0 < n → u n ≠ 0)
    (hloc : ∀ p : ℕ, Nat.Prime p → IsLocallyRealizableAt u p) :
    IsRealizable u :=
  lprRealizable_of_forall_prime_local u hu hloc

/-- Lehmer--Pierce sequences are locally realizable at every prime, for monic
`f` with `Res(f, Xⁿ − 1) ≠ 0` for all `n ≥ 1`. -/
public theorem isLocallyRealizableAt_lehmerPierce (f : Polynomial ℤ) (hf : f.Monic)
    (hres : ∀ n : ℕ, 0 < n → Polynomial.resultant f (Polynomial.X ^ n - 1) ≠ 0)
    (p : ℕ) (hp : Nat.Prime p) :
    IsLocallyRealizableAt
      (fun n => Int.natAbs (Polynomial.resultant f (Polynomial.X ^ n - 1))) p :=
  lprLocalRealizable f hf hres p hp

/-- Lehmer--Pierce sequences are realizable, for monic `f` with
`Res(f, Xⁿ − 1) ≠ 0` for all `n ≥ 1`. -/
public theorem isRealizable_lehmerPierce (f : Polynomial ℤ) (hf : f.Monic)
    (hres : ∀ n : ℕ, 0 < n → Polynomial.resultant f (Polynomial.X ^ n - 1) ≠ 0) :
    IsRealizable (fun n => Int.natAbs (Polynomial.resultant f (Polynomial.X ^ n - 1))) :=
  lprRealizable_of_forall_prime_local _
    (fun n hn => Int.natAbs_ne_zero.mpr (hres n hn))
    (fun p hp => lprLocalRealizable f hf hres p hp)

/-- Fibonacci is locally realizable at primes congruent to `±1` mod 5. -/
public theorem isLocallyRealizableAt_fib (p : ℕ) (hp : Nat.Prime p)
    (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    IsLocallyRealizableAt Nat.fib p :=
  lprFibLocal p hp h5

/-- Bernoulli denominators are locally realizable at every prime. -/
public theorem isLocallyRealizableAt_bernoulli_den (p : ℕ) (hp : Nat.Prime p) :
    IsLocallyRealizableAt (fun n => (bernoulli (2 * n)).den) p :=
  lprBernoulliLocal p hp

/-- Bernoulli denominators are realizable. -/
public theorem isRealizable_bernoulli_den :
    IsRealizable (fun n => (bernoulli (2 * n)).den) :=
  lprRealizable_of_forall_prime_local _ (fun _ _ => Rat.den_nz _)
    (fun p hp => lprBernoulliLocal p hp)

/--
Every Lehmer--Pierce sequence, for monic `f ∈ ℤ[X]` with `1 ≤ f.natDegree` and
`Res(f, Xⁿ − 1) ≠ 0` for all `n ≥ 1`, is everywhere locally realizable and hence realizable, the Fibonacci sequence is locally realizable at primes congruent
to `\pm1` modulo 5, and the denominator sequence of `B_{2n}` is everywhere
locally realizable and hence realizable.

Source: G. Everest, A. J. van der Poorten, Y. Puri, and T. Ward, "Integer
Sequences and Periodic Points," Journal of Integer Sequences 5 (2002),
Article 02.2.3, Theorem (label bernoulliandmersenne), lines 354–361,
https://cs.uwaterloo.ca/journals/JIS/VOL5/Ward/ward2.tex

The Lehmer--Pierce term is `|Res(f, X^n - 1)|`; realizability is
periodic-point counting for an endomorphism.

-/
public theorem lehmerPierce_fibonacci_bernoulli_local_realizability :
    ∀ (f : Polynomial ℤ), f.Monic → 1 ≤ f.natDegree →
      (∀ n : ℕ, 0 < n → Polynomial.resultant f (Polynomial.X ^ n - 1) ≠ 0) →
      let IsRealizable : (ℕ → ℕ) → Prop :=
        fun u => ∃ (X : Type) (T : X → X), ∀ n : ℕ, 0 < n →
          ∃ (_ : Finite {x : X // (T^[n]) x = x}),
            Nat.card {x : X // (T^[n]) x = x} = u n;
      let pPart : (ℕ → ℕ) → ℕ → (ℕ → ℕ) :=
        fun u p n => if u n = 0 then 0 else p ^ padicValNat p (u n);
      let IsLocalAt : (ℕ → ℕ) → ℕ → Prop := fun u p => IsRealizable (pPart u p);
      let LP : (ℕ → ℕ) :=
        fun n => Int.natAbs (Polynomial.resultant f (Polynomial.X ^ n - 1));
      let B : (ℕ → ℕ) := fun n => (bernoulli (2 * n)).den;
      ((∀ p : ℕ, Nat.Prime p → IsLocalAt LP p) ∧ IsRealizable LP) ∧
        (∀ p : ℕ, Nat.Prime p → (p % 5 = 1 ∨ p % 5 = 4) → IsLocalAt Nat.fib p) ∧
        ((∀ p : ℕ, Nat.Prime p → IsLocalAt B p) ∧ IsRealizable B) := by
  intro f hf _hdeg hres
  exact ⟨⟨fun p hp => isLocallyRealizableAt_lehmerPierce f hf hres p hp,
    isRealizable_lehmerPierce f hf hres⟩,
    fun p hp h5 => isLocallyRealizableAt_fib p hp h5,
    ⟨fun p hp => isLocallyRealizableAt_bernoulli_den p hp, isRealizable_bernoulli_den⟩⟩

end MetaMathlibExt
