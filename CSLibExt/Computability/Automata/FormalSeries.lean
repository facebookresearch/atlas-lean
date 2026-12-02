/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Formal power series on a free monoid
-/
module

public import MathlibExt.Algebra.FreeMonoid.MulAntidiagonal
public import Mathlib.Algebra.TotalMonoidAlgebra.Defs

/-!
# Formal power series on a free monoid

For a semiring $S$ and an alphabet $\Sigma$, a series is a map $r : \Sigma^* \to S$, written
$(r, w)$ for $r(w)$. The series form the total monoid algebra
$S\langle\langle\Sigma^*\rangle\rangle$ of the free monoid: addition is pointwise, and the
Cauchy product
$(r_1 \cdot r_2, w) = \sum_{w = uv} (r_1, u)(r_2, v)$ sums over the $|w| + 1$ factorizations of
$w$, which makes the series a semiring whose unit is the characteristic series of
$\{\varepsilon\}$. This file adds supports, characteristic series, the Hadamard product,
monomials, proper series and their iteration. The semiring $S$ is Mathlib's `Semiring`, and the
alphabet need not be finite.

## References

- Manfred Droste and Dietrich Kuske, *Weighted automata*, in J.-É. Pin (ed.), *Handbook of
  Automata Theory*, vol. I, EMS Press (2021), Chapter 4: Definition 2.2 (semirings), the
  paragraphs after Definitions 2.3 and 2.4 (series, supports, characteristic series) and §4
  (sum, Hadamard product, monomials, Cauchy product, proper series and iteration).
-/

@[expose] public section

namespace Cslib.Automata

open FreeMonoid TotalMonoidAlgebra

/-- **Formal power series on a free monoid.** The series $r : \Sigma^* \to S$ over a semiring $S$,
written $S\langle\langle\Sigma^*\rangle\rangle$: the total monoid algebra of the free monoid
$\Sigma^*$, with pointwise addition and the Cauchy product
$(r_1 \cdot r_2, w) = \sum_{w = uv} (r_1, u)(r_2, v)$, a semiring with unit $1_{\{\varepsilon\}}$
(Droste and Kuske, §4). The coefficient $(r, w)$ is `r.coeff w`. -/
abbrev FormalSeries (S : Type*) [Semiring S] (Sig : Type*) :=
  TotalMonoidAlgebra S (FreeMonoid Sig)

namespace FormalSeries

variable {S : Type*} [Semiring S] {Sig : Type*}

/-- **Cauchy product.** $(r_1 \cdot r_2, w) = \sum_{w = uv} (r_1, u)(r_2, v)$, the sum running over
the factorizations of $w$ into a prefix of length $i$ and the remaining suffix,
$0 \le i \le |w|$. -/
theorem coeff_mul_eq_sum (r₁ r₂ : FormalSeries S Sig) (w : FreeMonoid Sig) :
    (r₁ * r₂).coeff w = ∑ i : Fin (w.toList.length + 1),
      r₁.coeff (ofList (w.toList.take i)) * r₂.coeff (ofList (w.toList.drop i)) := by
  rw [TotalMonoidAlgebra.coeff_mul, FreeMonoid.mulAntidiagonal_eq_cuts, FreeMonoid.cuts,
    Finset.sum_map]
  rfl

/-- **Unit of the Cauchy product.** The unit series is the characteristic series of
$\{\varepsilon\}$: it takes the value $1$ on the empty word and $0$ elsewhere. -/
theorem coeff_one [DecidableEq Sig] (w : FreeMonoid Sig) :
    (1 : FormalSeries S Sig).coeff w = if w = 1 then 1 else 0 := by
  rw [one_def, coeff_single, Pi.single_apply]

/-- **Support of a series.** $\mathrm{supp}(r) = \{w \in \Sigma^* : (r, w) \ne 0\}$
(Droste and Kuske, after Definition 2.4). -/
def support (r : FormalSeries S Sig) : Set (FreeMonoid Sig) :=
  {w | r.coeff w ≠ 0}

/-- **Characteristic series of a language.** For $L \subseteq \Sigma^*$, the series $1_L$ with
$(1_L, w) = 1$ for $w \in L$ and $(1_L, w) = 0$ otherwise (Droste and Kuske, after
Definition 2.4). -/
def charSeries (L : Set (FreeMonoid Sig)) [DecidablePred (· ∈ L)] : FormalSeries S Sig :=
  .ofCoeff fun w => if w ∈ L then 1 else 0

/-- **Hadamard product.** The pointwise product $(r_1 \odot r_2, w) = (r_1, w)(r_2, w)$
(Droste and Kuske, §4). -/
def hadamard (r₁ r₂ : FormalSeries S Sig) : FormalSeries S Sig :=
  .ofCoeff fun w => r₁.coeff w * r₂.coeff w

/-- **Monomial.** A series with at most one word in its support, $|\mathrm{supp}(r)| \le 1$; the
monomial with value $s$ on $w$ is `single w s`. The monomials $s\,a$ with
$a \in \Sigma \cup \{\varepsilon\}$, from which rational series are built, are `single (of a) s`
and `single 1 s` (Droste and Kuske, §4 and Definition 4.1). -/
def IsMonomial (r : FormalSeries S Sig) : Prop :=
  r.support.Subsingleton

/-- **Proper series.** A series is proper if its value on the empty word is $0$:
$(r, \varepsilon) = 0$ (Droste and Kuske, §4). -/
def IsProper (r : FormalSeries S Sig) : Prop :=
  r.coeff 1 = 0

/-- **Iteration of a series.** $(r^*, w) = \sum_{0 \le n \le |w|} (r^n, w)$. For a proper series
$r$, the family $(r^n)_{n \ge 0}$ is locally finite, and $r^* = \sum_{n \ge 0} r^n$
(Droste and Kuske, §4); the iteration is defined only for proper series there. -/
def iteration [DecidableEq Sig] (r : FormalSeries S Sig) : FormalSeries S Sig :=
  .ofCoeff fun w => ∑ n ∈ Finset.range (w.toList.length + 1), (r ^ n).coeff w

theorem support_charSeries [Nontrivial S] (L : Set (FreeMonoid Sig)) [DecidablePred (· ∈ L)] :
    (charSeries L : FormalSeries S Sig).support = L := by
  ext w
  by_cases hw : w ∈ L <;> simp [support, charSeries, hw]

/-- **Hadamard product of characteristic series.** $1_K \odot 1_L = 1_{K \cap L}$. -/
theorem hadamard_charSeries (K L : Set (FreeMonoid Sig)) [DecidablePred (· ∈ K)]
    [DecidablePred (· ∈ L)] :
    hadamard (charSeries K : FormalSeries S Sig) (charSeries L) = charSeries (K ∩ L) := by
  apply coeff_injective
  funext w
  by_cases hK : w ∈ K <;> by_cases hL : w ∈ L <;> simp [hadamard, charSeries, hK, hL]

theorem isMonomial_single [DecidableEq Sig] (w : FreeMonoid Sig) (s : S) :
    IsMonomial (single w s : FormalSeries S Sig) := by
  intro u hu v hv
  simp only [support, Set.mem_ofPred_eq, coeff_single, Pi.single_apply] at hu hv
  split_ifs at hu hv with h1 h2
  · rw [h1, h2]
  all_goals exact absurd rfl ‹(0 : S) ≠ 0›

/-- **Monomials are single-word series.** A series has at most one word in its support exactly
when it is `single w s` for some word $w$ and some $s \in S$. -/
theorem isMonomial_iff [DecidableEq Sig] (r : FormalSeries S Sig) :
    r.IsMonomial ↔ ∃ w s, r = single w s := by
  constructor
  · intro hr
    by_cases h : ∃ w, r.coeff w ≠ 0
    · obtain ⟨w, hw⟩ := h
      refine ⟨w, r.coeff w, coeff_injective (funext fun v => ?_)⟩
      rw [coeff_single, Pi.single_apply]
      split_ifs with hv
      · rw [hv]
      · by_contra hne
        exact hv (hr hne hw)
    · push Not at h
      refine ⟨1, 0, coeff_injective (funext fun v => ?_)⟩
      simp [h v]
  · rintro ⟨w, s, rfl⟩
    exact isMonomial_single w s

variable [DecidableEq Sig]

/-- **Powers of a proper series vanish on short words.** If $r$ is proper, then
$(r^n, w) = 0$ for $n > |w|$ (Droste and Kuske, §4). -/
theorem coeff_pow_eq_zero_of_length_lt {r : FormalSeries S Sig} (hr : r.IsProper) :
    ∀ {n : ℕ} {w : FreeMonoid Sig}, w.toList.length < n → (r ^ n).coeff w = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w, h => by
    rw [pow_succ, TotalMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' : p.1 * p.2 = w := Finset.mem_mulAntidiagonal.1 hp
    by_cases h2 : p.2 = 1
    · rw [h2, show r.coeff 1 = 0 from hr, mul_zero]
    · have hlen : p.1.toList.length + p.2.toList.length = w.toList.length := by
        rw [← hp', toList_mul, List.length_append]
      have hpos : 0 < p.2.toList.length :=
        List.length_pos_iff.2 fun h0 => h2 (FreeMonoid.ext h0)
      rw [coeff_pow_eq_zero_of_length_lt hr (by omega), zero_mul]

/-- **Iteration as a locally finite sum.** For a proper series $r$ and any $N \ge |w|$,
$(r^*, w) = \sum_{0 \le n \le N} (r^n, w)$: the terms with $n > |w|$ vanish, so $r^*$ is the sum
$\sum_{n \ge 0} r^n$ of the locally finite family of powers. -/
theorem coeff_iteration_eq_sum {r : FormalSeries S Sig} (hr : r.IsProper)
    {w : FreeMonoid Sig} {N : ℕ} (hN : w.toList.length ≤ N) :
    (iteration r).coeff w = ∑ n ∈ Finset.range (N + 1), (r ^ n).coeff w := by
  change ∑ n ∈ Finset.range (w.toList.length + 1), (r ^ n).coeff w = _
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun n _ hn => ?_
  exact coeff_pow_eq_zero_of_length_lt hr (by simp only [Finset.mem_range] at hn; omega)

end FormalSeries

end Cslib.Automata
