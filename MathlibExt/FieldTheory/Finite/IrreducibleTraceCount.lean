/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Irreducible polynomials over a finite field with prescribed root trace

In each extension whose degree divides `n`, group elements by their minimal polynomials.
Scale the trace by the relative degree to keep the trace condition compatible across all
divisors. Möbius inversion then isolates the polynomials of degree `n`.
-/

namespace Polynomial.IrredTraceCount

open Module _root_.Polynomial

private theorem minpoly_fiber (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (f : K[X]) (hm : f.Monic) (hi : Irreducible f)
    (hd : f.natDegree ∣ Module.finrank K L) :
    Nat.card {x : L // minpoly K x = f} = f.natDegree := by
  have : Finite L := Module.finite_of_finite K
  let := Fintype.ofFinite L
  have hdiv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card] at hdiv
  have hs : (f.map (algebraMap K L)).Splits :=
    (FiniteField.isSplittingField_sub L K).splits.of_dvd
      (map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card)) (map_dvd _ hdiv)
  calc
    Nat.card {x : L // minpoly K x = f} = Nat.card (f.rootSet L) := by
      apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
      intro x
      rw [mem_rootSet_of_ne hi.ne_zero]
      exact ⟨fun h => h ▸ minpoly.aeval K x,
        fun h => (minpoly.eq_of_irreducible_of_monic hi h hm).symm⟩
    _ = f.natDegree := Nat.card_eq_fintype_card.trans
      (card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) hs)

open scoped Classical in
private theorem scaled_trace_card (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (p c : ℕ) [CharP K p] (t : K) :
    Nat.card {x : L // (c : K) * Algebra.trace K L x = t} =
      if p ∣ c then (if t = 0 then Nat.card K ^ Module.finrank K L else 0)
      else Nat.card K ^ (Module.finrank K L - 1) := by
  classical
  by_cases hd : p ∣ c
  · have hc := (CharP.cast_eq_zero_iff K p c).2 hd
    by_cases ht : t = 0
    · simpa [hd, hc, ht] using (Module.natCard_eq_pow_finrank (K := K) (V := L))
    · simp [hd, hc, ht, Ne.symm ht]
  · simp only [hd, ↓reduceIte]
    have hc : (c : K) ≠ 0 := (CharP.cast_eq_zero_iff K p c).not.mpr hd
    let f : L →ₗ[K] K := (c : K) • Algebra.trace K L
    change Nat.card {x : L // f x = t} = _
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨x, hx⟩ := Algebra.trace_surjective K L (y / (c : K))
      refine ⟨x, ?_⟩
      change (c : K) * Algebra.trace K L x = y
      rw [hx, mul_comm, div_mul_cancel₀ _ hc]
    obtain ⟨a, ha⟩ := hf t
    let e : {x : L // f x = t} ≃ LinearMap.ker f :=
      { toFun := fun x ↦ ⟨x.val - a, by
          rw [LinearMap.mem_ker, map_sub, x.property, ha, sub_self]⟩
        invFun := fun z ↦ ⟨z.val + a, by
          rw [map_add, LinearMap.mem_ker.mp z.property, zero_add, ha]⟩
        left_inv := fun x ↦ Subtype.ext (sub_add_cancel _ _)
        right_inv := fun z ↦ Subtype.ext (add_sub_cancel_right _ _) }
    have hr := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf] at hr
    simp at hr
    rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K)]
    congr 1
    omega

open scoped IntermediateField

private abbrev Weighted (K : Type*) [Field K] (s c : ℕ) (t : K) :=
  {f : K[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = s ∧ (c : K) * (-f.nextCoeff) = t}

private theorem finite_weighted (K : Type*) [Field K] [Finite K] (s c : ℕ) (t : K) :
    Finite (Weighted K s c t) := by
  let e := (monicEquivDegreeLT (R := K) s).trans (degreeLTEquiv K s).toEquiv
  have := Finite.of_equiv (Fin s → K) e.symm
  exact Finite.of_injective
    (fun f : Weighted K s c t => (⟨f.val, f.prop.1, f.prop.2.2.1⟩ :
      {p : K[X] // p.Monic ∧ p.natDegree = s}))
    (fun _ _ h => Subtype.ext (congrArg (fun p : {p : K[X] // p.Monic ∧ p.natDegree = s} =>
      p.val) h))

private theorem group_roots (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (m N : ℕ) (hm : finrank K L = m) (hmN : m ∣ N) (hN : 0 < N)
    (t : K) :
    Nat.card {x : L // ((N / m : ℕ) : K) * Algebra.trace K L x = t} =
      ∑ s ∈ m.divisors, s * Nat.card (Weighted K s (N / s) t) := by
  classical
  have hmem (x : L) : (minpoly K x).natDegree ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨hm ▸ minpoly.degree_dvd (.of_finite K x),
      (Nat.pos_of_dvd_of_pos hmN hN).ne'⟩
  have htrace (x : L) : ((N / m : ℕ) : K) * Algebra.trace K L x =
      ((N / (minpoly K x).natDegree : ℕ) : K) * (-(minpoly K x).nextCoeff) := by
    have htower : (minpoly K x).natDegree * finrank K⟮x⟯ L = m := by
      rw [← IntermediateField.adjoin.finrank (.of_finite K x), finrank_mul_finrank, hm]
    have hdiv : N / (minpoly K x).natDegree = N / m * finrank K⟮x⟯ L := by
      apply Nat.div_eq_of_eq_mul_left (minpoly.natDegree_pos (.of_finite K x))
      calc N = N / m * m := (Nat.div_mul_cancel hmN).symm
        _ = N / m * ((minpoly K x).natDegree * finrank K⟮x⟯ L) := by rw [htower]
        _ = _ := by ac_rfl
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, hdiv, Nat.cast_mul, mul_assoc]
  let e : {x : L // ((N / m : ℕ) : K) * Algebra.trace K L x = t} ≃
      (Σ s : ↥m.divisors, Σ f : Weighted K s (N / s) t, {x : L // minpoly K x = f.val}) := {
    toFun := fun ⟨x, hx⟩ => ⟨⟨_, hmem x⟩, ⟨minpoly K x, minpoly.monic (.of_finite K x),
      minpoly.irreducible (.of_finite K x), rfl, (htrace x).symm.trans hx⟩, ⟨x, rfl⟩⟩
    invFun := fun ⟨_, f, x, hx⟩ => ⟨x, by rw [htrace, hx, f.prop.2.2.1]; exact f.prop.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨s, hs⟩, ⟨f, hf, hi, hdeg, hw⟩, x, hx⟩
      change minpoly K x = f at hx
      change f.natDegree = s at hdeg
      subst f
      subst s
      rfl }
  have : Finite L := Module.finite_of_finite K
  let (s : ℕ) : Fintype (Weighted K s (N / s) t) :=
    @Fintype.ofFinite _ (finite_weighted K s (N / s) t)
  rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort m.divisors]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_sigma]
  have hcard (f : Weighted K s (N / s) t) : Nat.card {x : L // minpoly K x = f.val} = s := by
    rw [minpoly_fiber K L f.val f.prop.1 f.prop.2.1, f.prop.2.2.1]
    rw [hm, f.prop.2.2.1]
    exact (Nat.mem_divisors.mp s.prop).1
  simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

private theorem invert_divisor (N : ℕ) (hN : 0 < N) (F G : ℕ → ℤ)
    (h : ∀ m ∈ N.divisors, (∑ s ∈ m.divisors, G s) = F m) :
    G N = ∑ d ∈ N.divisors, ArithmeticFunction.moebius d * F (N / d) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f := G) (g := F)
    {m | m ∣ N} (fun _ _ h₁ h₂ => dvd_trans h₁ h₂)).mp
    (fun m _ hm => h m (Nat.mem_divisors.mpr ⟨hm, hN.ne'⟩)) N hN (dvd_refl N)
  exact hinv.symm.trans
    (Nat.sum_divisorsAntidiagonal (fun d m => ArithmeticFunction.moebius d * F m))

private theorem split_sum {T : Type*} [Zero T] [DecidableEq T]
    (N p : ℕ) (hN : 0 < N) (q : ℤ) (t : T) (F : ℕ → ℤ)
    (hF : ∀ m ∈ N.divisors, F m =
      if p ∣ N / m then (if t = 0 then q ^ m else 0) else q ^ (m - 1)) :
    (∑ d ∈ N.divisors, ArithmeticFunction.moebius d * F (N / d)) =
      (if t = 0 then ∑ d ∈ N.divisors with p ∣ d, ArithmeticFunction.moebius d * q ^ (N / d)
       else 0) +
      ∑ d ∈ N.divisors with ¬ p ∣ d, ArithmeticFunction.moebius d * q ^ (N / d - 1) := by
  calc
    _ = ∑ d ∈ N.divisors, if p ∣ d then
          ArithmeticFunction.moebius d * (if t = 0 then q ^ (N / d) else 0)
        else ArithmeticFunction.moebius d * q ^ (N / d - 1) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd := Nat.dvd_of_mem_divisors hd
      rw [hF _ (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hN.ne'⟩),
        Nat.div_div_self hdvd hN.ne', mul_ite]
    _ = _ := by rw [Finset.sum_ite]; by_cases ht : t = 0 <;> simp [ht]

end Polynomial.IrredTraceCount

namespace Polynomial

open IrredTraceCount

open scoped Classical in
/-- **Monic irreducible polynomials with a prescribed root trace.** Let $K$ have order $q$ and
characteristic $p$, and let $n>0$ and $t\in K$. Write $I_q(n,t)$ for the number of monic
irreducible degree-$n$ polynomials whose roots have field trace $t$ from the degree-$n$
extension to $K$. For such a polynomial this is the negative of the coefficient of $X^{n-1}$.
Then

$$nI_q(n,t)=\sum_{d\mid n,\ p\nmid d}\mu(d)q^{n/d-1}
+\mathbf{1}_{t=0}\sum_{d\mid n,\ p\mid d}\mu(d)q^{n/d}.$$

The first sum is the same for every nonzero trace; the second sum is the correction for zero.

Source: F. Ruskey, C. R. Miers and J. Sawada, *The Number of Irreducible Polynomials and Lyndon
Words with Given Trace*, SIAM Journal on Discrete Mathematics 14 (2001), no. 2, 240–245,
[DOI](https://doi.org/10.1137/S0895480100368050), read in the
[author copy](https://www.cis.uoguelph.ca/~sawada/papers/traceq.pdf), Theorem 1.1, (1.3),
p. 240, and the last display of §3, p. 243. They prescribe the coefficient itself and credit
Carlitz [1] with a different equivalent expression. Substituting $-t$ for their coefficient
trace and multiplying by $n$ gives the root-trace normalization here. -/
public theorem natCard_monic_irreducible_rootTrace (K : Type*) [Field K] [Finite K]
    (p : ℕ) [CharP K p] (n : ℕ) (hn : 0 < n) (t : K) :
    (n : ℤ) * (Nat.card {f : K[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧
      -f.nextCoeff = t} : ℤ) =
        (∑ d ∈ n.divisors with ¬p ∣ d,
          ArithmeticFunction.moebius d * (Nat.card K : ℤ) ^ (n / d - 1)) +
        (if t = 0 then ∑ d ∈ n.divisors with p ∣ d,
          ArithmeticFunction.moebius d * (Nat.card K : ℤ) ^ (n / d) else 0) := by
  classical
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let q := Nat.card K
  let G (s : ℕ) : ℤ := (s : ℤ) * (Nat.card (Weighted K s (n / s) t) : ℤ)
  let F (m : ℕ) : ℤ := if p ∣ n / m then (if t = 0 then (q : ℤ) ^ m else 0)
    else (q : ℤ) ^ (m - 1)
  have sumG (m : ℕ) (hm : m ∈ n.divisors) : ∑ s ∈ m.divisors, G s = F m := by
    have hmn := Nat.dvd_of_mem_divisors hm
    let _ : NeZero m := ⟨(Nat.pos_of_mem_divisors hm).ne'⟩
    let L := FiniteField.Extension K p m
    have he : Module.finrank K L = m := FiniteField.finrank_extension K p m
    have hgroup := group_roots K L m n he hmn hn t
    have hcard := scaled_trace_card K L p (n / m) t
    rw [he] at hcard
    have hcount := hgroup.symm.trans hcard
    change ∑ s ∈ m.divisors, (s : ℤ) * (Nat.card (Weighted K s (n / s) t) : ℤ) = _
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hcount
    by_cases hpc : p ∣ n / m <;> by_cases ht : t = 0 <;>
      simpa only [F, q, hpc, ht, ite_true, ite_false, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_zero] using hcast
  have result := (invert_divisor n hn F G sumG).trans
    (split_sum n p hn q t F fun _ _ => rfl)
  simpa only [G, Weighted, Nat.div_self hn, Nat.cast_one, one_mul, q, add_comm] using result

end Polynomial
