/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Compositions with an odd number of parts

This module proves a roots-of-unity partial fraction identity and relates linear and circular
composition counts when the parts are unrestricted.

## Roots-of-unity partial fractions

For natural numbers `α < β`, with `ζ = e^{2πi/β}`, and a complex number `u` with
`1 - u ^ β ≠ 0`,
`u ^ α / (1 - u ^ β) = (1 / β) ∑_{k < β} ζ ^ (-k α) / (1 - ζ ^ k u)`
(`MetaMathlibExt.pow_div_one_sub_pow_eq_sum`): the partial fraction decomposition of
`u ^ α / (1 - u ^ β)` over the `β`-th roots of unity.

## Proof outline

Since `ζ` is a primitive `β`-th root of unity, `(ζ ^ k u) ^ β = u ^ β`, so no denominator
`1 - ζ ^ k u` vanishes, and the geometric sum gives
`1 / (1 - ζ ^ k u) = (∑_{j < β} (ζ ^ k u) ^ j) / (1 - u ^ β)`. After exchanging the two sums,
the coefficient of `u ^ j / (1 - u ^ β)` is `∑_{k < β} (ζ ^ (j - α)) ^ k`. It is `β` when
`j = α`, and `0` otherwise: for `j ≠ α` with `j, α < β`, `β` does not divide `j - α`, so
`ζ ^ (j - α)` is a `β`-th root of unity different from `1`.

## Implementation notes

For the first identity of Bowman's Lemma 9, split the circular cut sets according to whether
they contain the last edge. Those with that edge cut correspond to linear compositions. For the
second identity, delete the last cut, which shifts the residue. The singleton cut set becomes
empty and accounts for the extra term in residue one.

`pow_div_one_sub_pow_eq_sum` keeps the full name, the statement and the docstring it had as a
wanted theorem in `WantedExt.Combinatorics.Enumerative.CompositionsOddPartsWanted`, which
imports this module.

## References

The theorem docstrings cite Joshua P. Bowman's *Compositions with an Odd Number of Parts, and
Other Congruences* (Journal of Integer Sequences, 2024). The partial-fraction proof here is
self-contained. Both composition identities follow Bowman's bijective proof of Lemma 9, p. 15.
For the linear formula of Theorem 10, pp. 15–17, we group cuts by cardinality, apply the finite
roots-of-unity filter, and pair conjugate frequencies. This requires `q < m` and either `n ≥ 2`
or `n = 1` with `m` odd: for even `m`, the midpoint term vanishes only if `n ≥ 2`.
For the circular formula of Theorem 10, p. 15, with `q < m` and `n ≥ 1`, apply the second
identity of Lemma 9 in reverse at size `n + 1`. For `m = 1`, count all nonempty cut sets.
See *Compositions with an Odd Number of Parts, and Other Congruences*, Journal of Integer
Sequences 27 (2024), Article 24.3.6,
https://cs.uwaterloo.ca/journals/JIS/VOL27/Bowman/bowman4.pdf.
-/

namespace MetaMathlibExt

@[expose] public section

/-- The multiplicity function (indicator sequence `i(A; n)`) of a set `A ⊆ ℕ`: `1` on `A`,
`0` off `A`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 2 (`jis-2024-24.3.6-thm-3`). -/
public def setMultiplicity (A : Set ℕ) [DecidablePred (· ∈ A)] (a : ℕ) : ℕ :=
  if a ∈ A then 1 else 0

/- The defining equation for `setMultiplicity`. -/
public theorem setMultiplicity_eq_ite (A : Set ℕ) [DecidablePred (· ∈ A)] (a : ℕ) :
    setMultiplicity A a = if a ∈ A then 1 else 0 := rfl

/-- `b(ℕ_[μ], m, q; n)`: the number of (linear) compositions of `n` with parts in the multiset
`ℕ_[μ]` whose number of parts is congruent to `q` modulo `m`; a composition with `k` parts is a
`k`-tuple of positive integers summing to `n`, weighted by its `∏ μ(part)` colorings. The empty
composition of `0` has `0` parts.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 3 (`jis-2024-24.3.6-thm-3`). -/
public def compositionCountMod (μ : ℕ → ℕ) (m q n : ℕ) : ℕ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = q % m),
    ∑ c ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun c => ∀ i, 0 < c i), ∏ i, μ (c i)

/- The defining tuple sum for `compositionCountMod`. -/
public theorem compositionCountMod_eq_sum (μ : ℕ → ℕ) (m q n : ℕ) :
    compositionCountMod μ m q n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = q % m),
        ∑ c ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun c => ∀ i, 0 < c i), ∏ i, μ (c i) :=
  rfl

/-- The size of the part of a circular composition of `n` that starts right after the removed
edge `s`. The cycle graph `C_n` has vertices `0, …, n - 1` and edges `s = {s, s + 1 mod n}`;
a circular composition is a nonempty set `S` of removed edges, and the part after edge `s`
ends at the next removed edge, so its size is the least `d ∈ [1, n]` with `(s + d) % n ∈ S`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 2 (`jis-2024-24.3.6-thm-3`). -/
public def circularPartSize (n : ℕ) (S : Finset ℕ) (s : ℕ) : ℕ :=
  (((Finset.Icc 1 n).filter fun d => (s + d) % n ∈ S).min).untopD 0

/- The defining minimum for `circularPartSize`. -/
public theorem circularPartSize_eq_min (n : ℕ) (S : Finset ℕ) (s : ℕ) :
    circularPartSize n S s =
      (((Finset.Icc 1 n).filter fun d => (s + d) % n ∈ S).min).untopD 0 := rfl

/-- `c(ℕ_[μ], m, q; n)`: the number of circular compositions of `n` (nonempty sets of removed
edges of the cycle graph `C_n`, one part per removed edge) with parts in `ℕ_[μ]` whose number
of parts is congruent to `q` modulo `m`, each weighted by its `∏ μ(part size)` colorings.
There are none for `n = 0`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 3 (`jis-2024-24.3.6-thm-3`). -/
public def circularCompositionCountMod (μ : ℕ → ℕ) (m q n : ℕ) : ℕ :=
  ∑ S ∈ (Finset.range n).powerset.filter (fun S => S.Nonempty ∧ S.card % m = q % m),
    ∏ s ∈ S, μ (circularPartSize n S s)

/- The defining cut-set sum for `circularCompositionCountMod`. -/
public theorem circularCompositionCountMod_eq_sum (μ : ℕ → ℕ) (m q n : ℕ) :
    circularCompositionCountMod μ m q n =
      ∑ S ∈ (Finset.range n).powerset.filter (fun S => S.Nonempty ∧ S.card % m = q % m),
        ∏ s ∈ S, μ (circularPartSize n S s) := rfl

private theorem sum_zpow_range_eq_ite {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (a : ℤ) :
    ∑ k ∈ Finset.range m, (ζ ^ a) ^ k = if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
  by_cases ha : (m : ℤ) ∣ a
  · simp [ha, (hζ.zpow_eq_one_iff_dvd a).mpr ha]
  · have hne : ζ ^ a ≠ 1 := fun h => ha ((hζ.zpow_eq_one_iff_dvd a).mp h)
    rw [ite_eq_right ha, geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm a,
      zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, sub_self, zero_div]

/-- **Roots-of-unity partial fraction identity.** Let $\alpha < \beta$ be natural numbers and
let $\zeta = e^{2 \pi i / \beta}$. For every complex number $u$ with $1 - u^\beta \ne 0$,
$$\frac{u^\alpha}{1 - u^\beta} =
\frac{1}{\beta} \sum_{k=0}^{\beta - 1} \frac{\zeta^{-k \alpha}}{1 - \zeta^k u}.$$

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Lemma 7 (`jis-2024-24.3.6-lem-7`). -/
public theorem pow_div_one_sub_pow_eq_sum (α β : ℕ) (hα : α < β)
    (u : ℂ) (hu : 1 - u ^ β ≠ 0) :
    u ^ α / (1 - u ^ β)
      = (1 / (β : ℂ)) * ∑ k ∈ Finset.range β,
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (β : ℂ)))
              ^ (-((k : ℤ) * (α : ℤ)))
            / (1 - (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (β : ℂ)))
              ^ k * u) := by
  set ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (β : ℂ))
  have hβ0 : β ≠ 0 := by omega
  have hζ : IsPrimitiveRoot ζ β := Complex.isPrimitiveRoot_exp β hβ0
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hβ0
  have hβC : (β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hβ0
  have hpow (k : ℕ) : (ζ ^ k * u) ^ β = u ^ β := by
    rw [mul_pow, ← pow_mul, mul_comm k β, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  -- No denominator vanishes: `ζ ^ k * u = 1` would give `u ^ β = 1`.
  have hden (k : ℕ) : 1 - ζ ^ k * u ≠ 0 := fun h => by
    apply hu
    rw [← hpow k, show ζ ^ k * u = 1 by linear_combination -h, one_pow, sub_self]
  -- Expand each term with the geometric sum `∑_{j < β} (ζ ^ k * u) ^ j`.
  have hterm (k : ℕ) : ζ ^ (-((k : ℤ) * (α : ℤ))) / (1 - ζ ^ k * u)
      = (∑ j ∈ Finset.range β, u ^ j * (ζ ^ ((j : ℤ) - α)) ^ k) / (1 - u ^ β) := by
    have hmul (j : ℕ) : u ^ j * (ζ ^ ((j : ℤ) - α)) ^ k
        = ζ ^ (-((k : ℤ) * (α : ℤ))) * (ζ ^ k * u) ^ j := by
      rw [mul_pow, ← pow_mul, ← zpow_natCast (ζ ^ ((j : ℤ) - α)), ← zpow_mul,
        ← zpow_natCast ζ (k * j), ← mul_assoc, ← zpow_add₀ hζ0, mul_comm]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl fun j _ => hmul j, ← Finset.mul_sum,
      div_eq_div_iff (hden k) hu, ← hpow k, ← geom_sum_mul_neg]
    ring
  have horth (j : ℕ) (hj : j ∈ Finset.range β) :
      ∑ k ∈ Finset.range β, (ζ ^ ((j : ℤ) - α)) ^ k = if j = α then (β : ℂ) else 0 := by
    rw [sum_zpow_range_eq_ite hζ]
    rw [Finset.mem_range] at hj
    have hdvd : (β : ℤ) ∣ (j : ℤ) - α ↔ j = α := by
      constructor
      · intro h
        have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr ⟨by omega, by omega⟩)
        omega
      · rintro rfl
        simp
    simp only [hdvd]
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j hj => by rw [horth j hj]]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range.mpr hα, ↓reduceIte]
  field_simp

private theorem card_positiveTuples (n k : ℕ) :
    ((Finset.Nat.antidiagonalTuple k n).filter (fun v => ∀ i, 0 < v i)).card =
      (Finset.univ.filter (fun c : Composition n => c.length = k)).card := by
  let toComposition (v : Fin k → ℕ)
      (hv : v ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun v => ∀ i, 0 < v i)) :
      Composition n :=
    ⟨List.ofFn v, List.forall_mem_ofFn_iff.mpr (Finset.mem_filter.mp hv).2 _, by
      rw [List.sum_ofFn]
      exact Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hv).1⟩
  refine Finset.card_bij toComposition ?_ ?_ ?_
  · intro v hv
    exact (Finset.mem_filter_univ _).mpr List.length_ofFn
  · intro v hv w hw h
    exact List.ofFn_injective (congrArg Composition.blocks h)
  · intro c hc
    have hlen : c.length = k := (Finset.mem_filter.mp hc).2
    subst k
    refine ⟨c.blocksFun, Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr
      c.sum_blocksFun, c.one_le_blocksFun⟩, ?_⟩
    exact Composition.ext c.ofFn_blocksFun

private theorem compositionCountMod_univ_eq_card {m q : ℕ} (hq : q < m) (n : ℕ) :
    compositionCountMod (setMultiplicity Set.univ) m q n =
      (Finset.univ.filter (fun c : Composition n => c.length % m = q)).card := by
  let lengths := (Finset.range (n + 1)).filter (fun k => k % m = q % m)
  calc
    compositionCountMod (setMultiplicity Set.univ) m q n =
        ∑ k ∈ lengths, (Finset.univ.filter (fun c : Composition n => c.length = k)).card := by
      rw [compositionCountMod_eq_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simpa [setMultiplicity_eq_ite] using card_positiveTuples n k
    _ = (Finset.univ.filter (fun c : Composition n => c.length ∈ lengths)).card :=
      Finset.sum_card_fiberwise_eq_card_filter Finset.univ lengths Composition.length
    _ = _ := by
      congr 1
      ext c
      simp [lengths, Nat.mod_eq_of_lt hq]

private def circularCutSets (m q n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powerset.filter (fun S => S.Nonempty ∧ S.card % m = q % m)

private theorem circularCompositionCountMod_univ_eq_card (m q n : ℕ) :
    circularCompositionCountMod (setMultiplicity Set.univ) m q n =
      (circularCutSets m q n).card := by
  simp [circularCompositionCountMod, circularCutSets, setMultiplicity]

/-- **Unrestricted circular compositions modulo one.** For every `n`, the number
`c(ℕ, 1, 0; n)` of circular compositions of `n` with unrestricted parts, that is, of nonempty
sets of removed edges of the cycle graph `C_n`, is `2 ^ n - 1`; both sides are `0` for `n = 0`. -/
public theorem circularCompositionCountMod_univ_one (n : ℕ) :
    circularCompositionCountMod (setMultiplicity Set.univ) 1 0 n = 2 ^ n - 1 := by
  rw [circularCompositionCountMod_univ_eq_card]
  simp only [circularCutSets, Nat.mod_one, and_true, Finset.nonempty_iff_ne_empty,
    Finset.filter_ne']
  rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
    Finset.card_powerset, Finset.card_range]

-- Mathlib encodes the internal boundaries, shifted down by one, as a subset of `Fin n`.
private def compositionCuts (n : ℕ) : Composition (n + 1) ≃ Finset (Fin n) :=
  (compositionEquiv (n + 1)).trans (compositionAsSetEquiv (n + 1))

/-- **Length from internal composition cuts.** Under Mathlib's cut-set equivalence, a set `s`
of shifted internal cuts of a composition of `n + 1` gives a composition of length `s.card + 1`.
-/
public theorem compositionCuts_length (n : ℕ) (s : Finset (Fin n)) :
    (((compositionEquiv (n + 1)).trans (compositionAsSetEquiv (n + 1))).symm s).length =
      s.card + 1 := by
  let e : Fin n ↪ Fin (n + 2) := (Fin.succEmb n).trans Fin.castSuccEmb
  let c := (compositionAsSetEquiv (n + 1)).symm s
  change c.toComposition.length = _
  have hb : c.boundaries = insert 0 (insert (Fin.last (n + 1)) (s.map e)) := by
    ext i
    change i ∈ { j : Fin (n + 2) | j = 0 ∨ j = Fin.last (n + 1) ∨
      ∃ (k : Fin n) (_ : k ∈ s), (j : ℕ) = (k : ℕ) + 1 }.toFinset ↔ _
    simp only [Set.toFinset_ofPred, Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_map,
      exists_prop, Fin.ext_iff]
    simp only [e, Function.Embedding.trans_apply, Fin.castSuccEmb_apply, Fin.val_castSucc,
      eq_comm (a := (i : ℕ))]
    rfl
  have notLast : Fin.last (n + 1) ∉ s.map e := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have hv : (i : ℕ) + 1 = n + 1 := congrArg Fin.val hi
    exact (Nat.ne_of_lt i.isLt) (Nat.add_right_cancel hv)
  have notZero : (0 : Fin (n + 2)) ∉ insert (Fin.last (n + 1)) (s.map e) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · have hv : 0 = n + 1 := congrArg Fin.val h
      omega
    · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      have hv : (i : ℕ) + 1 = 0 := congrArg Fin.val hi
      omega
  rw [CompositionAsSet.toComposition_length, CompositionAsSet.length, hb,
    Finset.card_insert_of_notMem notZero, Finset.card_insert_of_notMem notLast,
    Finset.card_map, Nat.add_sub_cancel]

private theorem card_circularCutSets_with_last (m q n : ℕ) :
    ((circularCutSets m q (n + 1)).filter (fun S => n ∈ S)).card =
      (Finset.univ.filter (fun c : Composition (n + 1) => c.length % m = q % m)).card := by
  let e := compositionCuts n
  let toCuts : Composition (n + 1) → Finset ℕ := fun c =>
    insert n ((e c).map Fin.valEmbedding)
  have notLast (s : Finset (Fin n)) : n ∉ s.map Fin.valEmbedding := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact (Nat.ne_of_lt i.isLt) hi
  have hcard (c : Composition (n + 1)) : (toCuts c).card = c.length := by
    change (insert n ((e c).map Fin.valEmbedding)).card = _
    have hlen : (e.symm (e c)).length = (e c).card + 1 := compositionCuts_length n (e c)
    rw [e.symm_apply_apply] at hlen
    rw [Finset.card_insert_of_notMem (notLast (e c)), Finset.card_map, hlen]
  symm
  refine Finset.card_bij (fun c _ => toCuts c) ?_ ?_ ?_
  · intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
      Finset.mem_insert_self _ _⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_lt i.isLt)
    · refine ⟨⟨n, Finset.mem_insert_self _ _⟩, ?_⟩
      rw [hcard]
      exact (Finset.mem_filter.mp hc).2
  · intro a _ b _ hab
    apply e.injective
    apply Finset.map_injective Fin.valEmbedding
    simpa only [toCuts, Finset.erase_insert (notLast _)] using
      congrArg (fun S : Finset ℕ => S.erase n) hab
  · intro S hS
    obtain ⟨hS, hn⟩ := Finset.mem_filter.mp hS
    obtain ⟨hsub, _, hmod⟩ := Finset.mem_filter.mp hS
    let s : Finset (Fin n) := Finset.univ.filter (fun i => (i : ℕ) ∈ S)
    have hs : s.map Fin.valEmbedding = S.erase n := by
      ext j
      simp only [Finset.mem_map, Finset.mem_erase, s, Finset.mem_filter_univ]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Nat.ne_of_lt i.isLt, hi⟩
      · rintro ⟨hne, hj⟩
        have hlt := Finset.mem_range.mp (Finset.mem_powerset.mp hsub hj)
        exact ⟨⟨j, by omega⟩, hj, rfl⟩
    have hEq : toCuts (e.symm s) = S := by
      change insert n ((e (e.symm s)).map Fin.valEmbedding) = S
      rw [e.apply_symm_apply, hs, Finset.insert_erase hn]
    refine ⟨e.symm s, (Finset.mem_filter_univ _).mpr ?_, hEq⟩
    rw [← hcard, hEq]
    exact hmod

/-- Lemma 9: for `0 ≤ q < m` and `n ≥ 1`, `b(ℕ, m, q; n) = c(ℕ, m, q; n) - c(ℕ, m, q; n - 1)`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Lemma 9 (`jis-2024-24.3.6-lem-9`). -/
public theorem compositionCountMod_univ_eq_circular_sub {m q n : ℕ} (hq : q < m)
    (hn : 0 < n) :
    (compositionCountMod (setMultiplicity Set.univ) m q n : ℤ)
      = circularCompositionCountMod (setMultiplicity Set.univ) m q n
        - circularCompositionCountMod (setMultiplicity Set.univ) m q (n - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_sub_one, compositionCountMod_univ_eq_card hq,
    circularCompositionCountMod_univ_eq_card]
  have hwithout : (circularCutSets m q (n + 1)).filter (fun S => n ∉ S) =
      circularCutSets m q n := by
    ext S
    simp only [circularCutSets, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hp⟩, hn⟩
      refine ⟨?_, hp⟩
      intro j hj
      have hlt := Finset.mem_range.mp (hsub hj)
      have hne : j ≠ n := fun h => hn (h ▸ hj)
      exact Finset.mem_range.mpr (by omega)
    · rintro ⟨hsub, hp⟩
      refine ⟨⟨?_, hp⟩, ?_⟩
      · intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hsub hj)))
      · exact fun h => Nat.lt_irrefl _ (Finset.mem_range.mp (hsub h))
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := circularCutSets m q (n + 1)) (fun S => n ∈ S)
  rw [hwithout, card_circularCutSets_with_last] at hsplit
  rw [Nat.mod_eq_of_lt hq] at hsplit
  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast hsplit

private theorem succ_mod_eq_iff {m q : ℕ} (hm : 1 < m) (hq : q < m) (k : ℕ) :
    (k + 1) % m = q ↔ k % m = (if q = 0 then m - 1 else q - 1) := by
  have hk : k % m < m := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hm]
  by_cases hs : k % m + 1 < m
  · rw [Nat.mod_eq_of_lt hs]
    split <;> omega
  · have he : k % m + 1 = m := by omega
    rw [he, Nat.mod_self]
    split <;> omega

/-- Lemma 9 (second identity): for `m > 1`, `0 ≤ q < m` and `n ≥ 1`, `b(ℕ, m, q; n)` equals
`c(ℕ, m, m - 1; n - 1)` if `q = 0`, `c(ℕ, m, 0; n - 1) + 1` if `q = 1`, and
`c(ℕ, m, q - 1; n - 1)` otherwise.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Lemma 9 (`jis-2024-24.3.6-lem-9`). -/
public theorem compositionCountMod_univ_eq_circular_pred {m q n : ℕ} (hm : 1 < m)
    (hq : q < m) (hn : 0 < n) :
    compositionCountMod (setMultiplicity Set.univ) m q n
      = if q = 0 then circularCompositionCountMod (setMultiplicity Set.univ) m (m - 1) (n - 1)
        else if q = 1 then
          circularCompositionCountMod (setMultiplicity Set.univ) m 0 (n - 1) + 1
        else circularCompositionCountMod (setMultiplicity Set.univ) m (q - 1) (n - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let withLast := (circularCutSets m q (n + 1)).filter (fun S => n ∈ S)
  let shifted := (Finset.range n).powerset.filter (fun S => (S.card + 1) % m = q)
  let residue := if q = 0 then m - 1 else q - 1
  let rest := circularCutSets m residue n
  have hres : residue < m := by
    dsimp only [residue]
    split <;> omega
  have hlast {S : Finset ℕ} (hS : S ⊆ Finset.range n) : n ∉ S :=
    fun h => Nat.lt_irrefl _ (Finset.mem_range.mp (hS h))
  -- Deleting the last cut reduces the number of cuts by one. The inverse reinserts that cut.
  have hbij : withLast.card = shifted.card := by
    refine Finset.card_bij (fun S _ => S.erase n) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hS, hnS⟩ := Finset.mem_filter.mp hS
      obtain ⟨hsub, _, hmod⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro j hj
        obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj
        have hlt := Finset.mem_range.mp (Finset.mem_powerset.mp hsub hjS)
        exact Finset.mem_range.mpr (by omega)
      · have hne : n ∉ S.erase n := fun h => (Finset.mem_erase.mp h).1 rfl
        rw [← Finset.card_insert_of_notMem hne, Finset.insert_erase hnS]
        simpa only [Nat.mod_eq_of_lt hq] using hmod
    · intro S hS U hU he
      exact (Finset.insert_erase (Finset.mem_filter.mp hS).2).symm.trans
        ((congrArg (insert n) he).trans (Finset.insert_erase (Finset.mem_filter.mp hU).2))
    · intro S hS
      obtain ⟨hS, hmod⟩ := Finset.mem_filter.mp hS
      have hsub := Finset.mem_powerset.mp hS
      have hnS := hlast hsub
      refine ⟨insert n S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩,
        Finset.mem_insert_self _ _⟩, Finset.erase_insert hnS⟩
      · refine Finset.mem_powerset.mpr ?_
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hsub hj)))
      · refine ⟨⟨n, Finset.mem_insert_self _ _⟩, ?_⟩
        simpa only [Finset.card_insert_of_notMem hnS, Nat.mod_eq_of_lt hq] using hmod
  have hlinear : compositionCountMod (setMultiplicity Set.univ) m q (n + 1) = shifted.card := by
    rw [compositionCountMod_univ_eq_card hq]
    simpa only [Nat.mod_eq_of_lt hq] using (card_circularCutSets_with_last m q n).symm.trans hbij
  -- The empty image is possible precisely for the one-part composition, in residue one.
  have hmem (S : Finset ℕ) : S ∈ shifted ↔ S ∈ rest ∨ (S = ∅ ∧ q = 1) := by
    constructor
    · intro hS
      obtain ⟨hsub, hmod⟩ := Finset.mem_filter.mp hS
      by_cases hs : S.Nonempty
      · left
        refine Finset.mem_filter.mpr ⟨hsub, hs, ?_⟩
        rw [Nat.mod_eq_of_lt hres]
        exact (succ_mod_eq_iff hm hq S.card).mp hmod
      · right
        have he := Finset.not_nonempty_iff_eq_empty.mp hs
        exact ⟨he, by simpa [he, Nat.mod_eq_of_lt hm] using hmod.symm⟩
    · rintro (hS | ⟨rfl, rfl⟩)
      · obtain ⟨hsub, _, hmod⟩ := Finset.mem_filter.mp hS
        refine Finset.mem_filter.mpr ⟨hsub, (succ_mod_eq_iff hm hq S.card).mpr ?_⟩
        simpa only [Nat.mod_eq_of_lt hres] using hmod
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa using Nat.mod_eq_of_lt hm⟩
  have hcard : shifted.card = rest.card + (if q = 1 then 1 else 0) := by
    by_cases hq1 : q = 1
    · have he : shifted = insert ∅ rest := by
        ext S
        simp only [hmem, hq1, and_true, Finset.mem_insert, or_comm]
      have hne : ∅ ∉ rest := fun h => (Finset.mem_filter.mp h).2.1.ne_empty rfl
      simp [hq1, he, Finset.card_insert_of_notMem hne]
    · have he : shifted = rest := by
        ext S
        simp [hmem, hq1]
      simp [hq1, he]
  rw [hlinear, hcard]
  simp only [Nat.succ_sub_one, circularCompositionCountMod_univ_eq_card]
  by_cases hq0 : q = 0
  · simp [hq0, rest, residue]
  · by_cases hq1 : q = 1
    · simp [hq1, rest, residue]
    · simp [hq0, hq1, rest, residue]

open Finset in
/-- **Binomial count for unrestricted linear compositions.** For `q < m`, the compositions of
`r + 1` with a number of parts congruent to `q` modulo `m` are counted by choosing `j` of the
`r` internal boundaries, where `j + 1` is congruent to `q`. -/
public theorem compositionCountMod_univ_succ_eq_sum_choose {m q : ℕ} (hq : q < m) (r : ℕ) :
    compositionCountMod (setMultiplicity Set.univ) m q (r + 1) =
      ∑ j ∈ (range (r + 1)).filter (fun j => (j + 1) % m = q), r.choose j := by
  rw [compositionCountMod_univ_eq_card hq]
  let cuts := (univ : Finset (Fin r)).powerset
  let sizes := (range (r + 1)).filter (fun j => (j + 1) % m = q)
  calc
    _ = (cuts.filter (fun s => s.card ∈ sizes)).card := by
      symm
      refine card_bijective (compositionCuts r).symm (compositionCuts r).symm.bijective ?_
      intro s
      have hs : s.card ≤ r := by simpa using card_le_univ s
      have hlen : ((compositionCuts r).symm s).length = s.card + 1 := compositionCuts_length r s
      simp [cuts, sizes, hs, hlen]
    _ = ∑ j ∈ sizes, (cuts.filter (fun s => s.card = j)).card :=
      (sum_card_fiberwise_eq_card_filter cuts sizes card).symm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [← powersetCard_eq_filter, card_powersetCard, card_univ, Fintype.card_fin]

open Finset in
private theorem composition_count_mul_eq_root_sum {m q r : ℕ} (hq : q < m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (m : ℂ) * (compositionCountMod (setMultiplicity Set.univ) m q (r + 1) : ℂ) =
      ∑ k ∈ range m, (ζ ^ k) ^ (1 - (q : ℤ)) * (1 + ζ ^ k) ^ r := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hmod (j : ℕ) : (m : ℤ) ∣ (j : ℤ) + 1 - q ↔ (j + 1) % m = q := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hq, Nat.cast_add, eq_comm] using
      (Nat.modEq_iff_dvd (a := q) (b := j + 1) (n := m)).symm
  calc
    _ = ∑ j ∈ range (r + 1),
        (if (j + 1) % m = q then (m : ℂ) else 0) * (r.choose j : ℂ) := by
      rw [compositionCountMod_univ_succ_eq_sum_choose hq, Nat.cast_sum, sum_filter, mul_sum]
      simp only [mul_ite, ite_mul, zero_mul, mul_zero]
    _ = ∑ j ∈ range (r + 1), ∑ k ∈ range m,
        (ζ ^ ((j : ℤ) + 1 - q)) ^ k * (r.choose j : ℂ) := by
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, sum_zpow_range_eq_ite hζ]
      simp only [hmod]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [add_comm 1 (ζ ^ k), add_pow, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [one_pow, mul_one, ← mul_assoc]
      congr 1
      rw [← zpow_natCast (ζ ^ ((j : ℤ) + 1 - q)), ← zpow_mul, mul_comm ((j : ℤ) + 1 - q),
        zpow_mul, zpow_natCast, ← zpow_natCast (ζ ^ k) j, ← zpow_add₀ (pow_ne_zero _ hz)]
      congr 1
      ring

-- Writing `1 + exp (2 θ i)` as `2 cos θ · exp (θ i)` separates amplitude and phase.
private theorem re_weighted_binomial (θ : ℝ) (r : ℕ) (a : ℤ) :
    ((Complex.exp ((2 * θ : ℝ) * Complex.I)) ^ a *
      (1 + Complex.exp ((2 * θ : ℝ) * Complex.I)) ^ r).re =
      (2 * Real.cos θ) ^ r * Real.cos (θ * ((r : ℝ) + 2 * a)) := by
  have hamp : 1 + Complex.exp ((2 * θ : ℝ) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
    push_cast
    rw [Complex.cos, neg_mul, div_eq_mul_inv]
    rw [show (2 : ℂ) * ((Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) *
          (2 : ℂ)⁻¹) = Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) by ring]
    rw [add_mul, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [add_comm 1]
    congr 2
    ring
  rw [hamp, mul_pow, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
  rw [mul_left_comm, ← Complex.exp_add, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [show (a : ℂ) * ((2 * θ : ℝ) * Complex.I) + (r : ℂ) * (θ * Complex.I) =
      ((θ * ((r : ℝ) + 2 * a) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]

open Finset in
-- The positive frequencies consist of two reflected halves and at most one fixed point.
private theorem sum_range_eq_head_add_double_sum {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ)
    (hreflect : ∀ k ≤ m, f (m - k) = f k)
    (hmid : ∀ k, 0 < k → m = 2 * k → f k = 0) :
    ∑ k ∈ range m, f k = f 0 + 2 * ∑ k ∈ Icc 1 ((m - 1) / 2), f k := by
  let lo := Icc 1 ((m - 1) / 2)
  let hi := Icc (m / 2 + 1) (m - 1)
  let mid := (Ico 1 m).filter fun k => k = m - k
  have hparts : Ico 1 m = lo ∪ hi ∪ mid := by
    ext k
    simp only [lo, hi, mid, mem_Ico, mem_Icc, mem_union, mem_filter]
    omega
  have hlohi : Disjoint lo hi := by
    rw [disjoint_left]
    intro k hl hh
    obtain ⟨_, hl⟩ := mem_Icc.mp hl
    obtain ⟨hh, _⟩ := mem_Icc.mp hh
    omega
  have hnoMid : Disjoint (lo ∪ hi) mid := by
    rw [disjoint_left]
    intro k hk hkm
    have he := (mem_filter.mp hkm).2
    rcases mem_union.mp hk with hl | hh
    · obtain ⟨_, hl⟩ := mem_Icc.mp hl
      omega
    · obtain ⟨hh, _⟩ := mem_Icc.mp hh
      omega
  have hhi : ∑ k ∈ hi, f k = ∑ k ∈ lo, f k := by
    refine sum_nbij (m - ·) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hl, hu⟩ := mem_Icc.mp hk
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      change m - a = m - b at hab
      have ha' := (mem_Icc.mp ha).2
      have hb' := (mem_Icc.mp hb).2
      omega
    · intro k hk
      obtain ⟨hl, hu⟩ := mem_Icc.mp hk
      exact ⟨m - k, mem_Icc.mpr ⟨by omega, by omega⟩, by change m - (m - k) = k; omega⟩
    · intro k hk
      exact (hreflect k (by have := (mem_Icc.mp hk).2; omega)).symm
  have hmidSum : ∑ k ∈ mid, f k = 0 := by
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨hmk, he⟩ := mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hmk
    exact hmid k hlo (by omega)
  have hsplit : range m = insert 0 (Ico 1 m) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hsplit, sum_insert (by simp), hparts, sum_union hnoMid, sum_union hlohi, hmidSum,
    add_zero, hhi, two_mul]

/-- Theorem 10 (linear compositions):
`b(ℕ, m, q; n) = 2^{n-1}/m + (2/m)∑_{k=1}^{⌊(m-1)/2⌋} (2 cos(πk/m))^{n-1} cos(πk(n+1-2q)/m)`
for `0 ≤ q < m`, under the added hypothesis `n ≥ 2`, or `n ≥ 1` and `m` odd. The paper states
`n ≥ 1`, but at `n = 1` with `m` even the omitted `k = m/2` term `(2 cos(π/2))⁰ cos(…)` is
nonzero: for `m = 2, q = 0, n = 1` the right side is `1/2` while `b(ℕ, 2, 0; 1) = 0`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 10 (`jis-2024-24.3.6-thm-10`). -/
public theorem compositionCountMod_univ_eq_cos_sum {m q n : ℕ} (hq : q < m)
    (hn : 2 ≤ n ∨ (0 < n ∧ Odd m)) :
    (compositionCountMod (setMultiplicity Set.univ) m q n : ℝ)
      = 2 ^ (n - 1) / m + 2 / m * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          (2 * Real.cos (Real.pi * k / m)) ^ (n - 1)
            * Real.cos (Real.pi * k * ((n : ℝ) + 1 - 2 * q) / m) := by
  have hm : 0 < m := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
  let θ (k : ℕ) := Real.pi * (k : ℝ) / (m : ℝ)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hroot (k : ℕ) : ζ ^ k = Complex.exp ((2 * θ k : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring
  let term (k : ℕ) : ℂ := (ζ ^ k) ^ (1 - (q : ℤ)) * (1 + ζ ^ k) ^ r
  have hreflect (k : ℕ) (hk : k ≤ m) : (term (m - k)).re = (term k).re := by
    have hconj : ζ ^ (m - k) = starRingEnd ℂ (ζ ^ k) := by
      rw [hroot, hroot, ← Complex.exp_conj]
      rw [show ((2 * θ (m - k) : ℝ) : ℂ) * Complex.I =
          starRingEnd ℂ (((2 * θ k : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        dsimp [θ]
        push_cast [Nat.cast_sub hk]
        field_simp [hmC]
        ring]
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have ht : term (m - k) = starRingEnd ℂ (term k) := by
      dsimp only [term]
      rw [hconj]
      simp only [map_mul, map_zpow₀, map_pow, map_add, map_one]
    rw [ht, Complex.conj_re]
  have hmid (k : ℕ) (hk : 0 < k) (he : m = 2 * k) : (term k).re = 0 := by
    have hr : r ≠ 0 := by
      rcases hn with hn | ⟨_, hodd⟩
      · omega
      · obtain ⟨a, ha⟩ := hodd
        omega
    have hangle : (2 * θ k : ℝ) = Real.pi := by
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      simp only [θ, he, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    have hneg : ζ ^ k = -1 := by rw [hroot, hangle]; exact Complex.exp_pi_mul_I
    simp [term, hneg, zero_pow hr]
  have hcount := congrArg Complex.re (composition_count_mul_eq_root_sum (r := r) hq hζ)
  change ((m : ℂ) * _).re = (∑ k ∈ Finset.range m, term k).re at hcount
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum] at hcount
  rw [sum_range_eq_head_add_double_sum hm _ hreflect hmid] at hcount
  have hzero : (term 0).re = (2 : ℝ) ^ r := by
    simp only [term, pow_zero, one_zpow, one_add_one_eq_two, one_mul,
      ← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hterm (k : ℕ) : (term k).re = (2 * Real.cos (θ k)) ^ r *
      Real.cos (Real.pi * k * (((r + 1 : ℕ) : ℝ) + 1 - 2 * q) / m) := by
    simp only [term, hroot, re_weighted_binomial]
    congr 2
    dsimp [θ]
    push_cast
    ring
  simp only [Nat.succ_sub_one, hzero, hterm] at hcount ⊢
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hmR]
  exact (mul_comm _ _).trans hcount

/-- Theorem 10 (circular compositions): for `0 ≤ q < m` and `n ≥ 1`,
`c(ℕ, m, q; n) = -[q = 0] + 2ⁿ/m + (2/m)∑_{k=1}^{⌊(m-1)/2⌋} (2 cos(πk/m))ⁿ cos(πk(n-2q)/m)`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 10 (`jis-2024-24.3.6-thm-10`). -/
public theorem circularCompositionCountMod_univ_eq_cos_sum {m q n : ℕ} (hq : q < m)
    (hn : 0 < n) :
    (circularCompositionCountMod (setMultiplicity Set.univ) m q n : ℝ)
      = (if q = 0 then -1 else 0) + 2 ^ n / m + 2 / m * ∑ k ∈ Finset.Icc 1 ((m - 1) / 2),
          (2 * Real.cos (Real.pi * k / m)) ^ n
            * Real.cos (Real.pi * k * ((n : ℝ) - 2 * q) / m) := by
  by_cases hm : 1 < m
  · let r := (q + 1) % m
    have hr : r < m := Nat.mod_lt _ (by omega)
    have hshift : compositionCountMod (setMultiplicity Set.univ) m r (n + 1) =
        circularCompositionCountMod (setMultiplicity Set.univ) m q n +
          (if q = 0 then 1 else 0) := by
      rw [compositionCountMod_univ_eq_circular_pred hm hr (by omega), Nat.add_sub_cancel]
      by_cases hlt : q + 1 < m
      · simp only [r, Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel]
        by_cases hq0 : q = 0 <;> simp [hq0]
      · have hwrap : q + 1 = m := by omega
        have hr0 : r = 0 := by simp [r, hwrap]
        have hq0 : q ≠ 0 := by omega
        have hpred : m - 1 = q := by omega
        simp [hr0, hq0, hpred]
    have hphase (k : ℕ) :
        Real.cos (Real.pi * k * (((n + 1 : ℕ) : ℝ) + 1 - 2 * r) / m) =
          Real.cos (Real.pi * k * ((n : ℝ) - 2 * q) / m) := by
      by_cases hlt : q + 1 < m
      · rw [show r = q + 1 from Nat.mod_eq_of_lt hlt]
        congr 1
        push_cast
        ring
      · have hwrap : q + 1 = m := by omega
        have hr0 : r = 0 := by simp [r, hwrap]
        have hwrapR : (q : ℝ) + 1 = m := by exact_mod_cast hwrap
        have hmR : (m : ℝ) ≠ 0 := by positivity
        rw [hr0]
        calc
          _ = Real.cos (Real.pi * k * ((n : ℝ) - 2 * q) / m + k * (2 * Real.pi)) := by
            congr 1
            push_cast
            field_simp
            rw [← hwrapR]
            ring
          _ = _ := Real.cos_add_nat_mul_two_pi _ k
    have hcount := congrArg (fun a : ℕ => (a : ℝ)) hshift
    rw [compositionCountMod_univ_eq_cos_sum hr (Or.inl (by omega))] at hcount
    simp only [Nat.cast_add, Nat.cast_one] at hphase
    simp only [Nat.add_sub_cancel, Nat.cast_add, apply_ite (Nat.cast : ℕ → ℝ),
      Nat.cast_one, Nat.cast_zero, hphase] at hcount
    by_cases hq0 : q = 0 <;> simp only [hq0, ite_true, ite_false] at hcount ⊢ <;>
      linarith only [hcount]
  · have hm1 : m = 1 := by omega
    subst m
    have hq0 : q = 0 := by omega
    subst q
    have hpow : 0 < (2 : ℕ) ^ n := by positivity
    norm_num [circularCompositionCountMod_univ_one, Nat.cast_sub hpow]
    ring

end

end MetaMathlibExt
