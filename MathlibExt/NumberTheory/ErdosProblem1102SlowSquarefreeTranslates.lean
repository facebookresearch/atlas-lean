/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# Erdős Problem 1102: arbitrarily slow growth with property P

For every nowhere-zero $f : \mathbb{N} \to \mathbb{N}$ tending to infinity, we construct a
strictly increasing sequence $A$ with $A_j/j \le f(j)$ for every $j$. For each positive
shift $n$, all but finitely many $n + A_j$ are divisible by a fixed prime square. The
nowhere-zero hypothesis makes explicit the lower bound $1 \le f(j)$ needed for an all-index
growth bound, even when $f$ is not monotone. The Lean sequence starts at $A_0 = 0$,
and the quotient at $j = 0$ is zero by convention.

## References

* Wouter van Doorn and Terence Tao, *Growth rates of sequences governed by the squarefree
  properties of their translates*, Acta Arithmetica 224 (2026), 173–195, Theorem 1(ii), §3.
  https://doi.org/10.4064/aa251207-28-5
* The Formal Conjectures statement `Erdos1102.erdos_1102.exists_sequence_with_P` points to an
  independent Lean formalization of the same result:
  https://github.com/Woett/Lean-files/blob/1e075c4f6e8a907b924647fa88238f978e941742/ErdosProblem1102PropertyP.lean
-/

open Filter

namespace MathlibExt.NumberTheory.ErdosProblem1102Wanted

@[expose] public section

/-- `A` has property P if shifted squarefree sets are always finite. -/
def HasPropertyP (A : Set ℕ) : Prop :=
  ∀ n ≥ 1, {a ∈ A | Squarefree (n + a)}.Finite

/-- Property-P sequences exist with arbitrarily slow decay (established). -/
def arbitrarilySlowP : Prop :=
  ∀ (f : ℕ → ℕ) (_ : Tendsto f atTop atTop) (_ : ∀ n, f n ≠ 0),
    ∃ A : ℕ → ℕ, StrictMono A ∧
    HasPropertyP (Set.range A) ∧
    ∀ j : ℕ, (A j : ℝ) / j ≤ f j

/-- **Instantiate the all-index slow-growth bound.** Given `arbitrarilySlowP` and a nowhere-zero
rate `f` tending to infinity, obtain a strictly increasing property-P sequence whose ratio
`A j / j` is at most `f j` at every index `j`. -/
theorem arbitrarilySlowP.exists_sequence (h : arbitrarilySlowP) (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (hpos : ∀ n, f n ≠ 0) :
    ∃ A : ℕ → ℕ, StrictMono A ∧ HasPropertyP (Set.range A) ∧
      ∀ j : ℕ, (A j : ℝ) / j ≤ f j :=
  h f hf hpos

end

private noncomputable def primeSquare (i : ℕ) : ℕ := (Nat.nth Nat.Prime i) ^ 2

private noncomputable def stageModulus (m : ℕ) : ℕ :=
  ∏ i ∈ Finset.range m, primeSquare i

private theorem primeSquare_pos (i : ℕ) : 0 < primeSquare i :=
  pow_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos _

private theorem stageModulus_mono : Monotone stageModulus := by
  intro m n hmn
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hmn)
    (fun i _ _ ↦ primeSquare_pos i)

/-- The stage is the largest feasible index at most `j`, using the whole tail of `f`
so that feasibility persists when `j` increases. -/
private theorem exists_stages (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hpos : ∀ j, f j ≠ 0) :
    ∃ s : ℕ → ℕ, Monotone s ∧ Tendsto s atTop atTop ∧ ∀ j, stageModulus (s j) ≤ f j := by
  classical
  let feasible (j : ℕ) := (Finset.range (j + 1)).filter (fun m ↦ ∀ k ≥ j, stageModulus m ≤ f k)
  have hne (j : ℕ) : (feasible j).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩⟩
    intro k _
    have hk : 1 ≤ f k := Nat.pos_of_ne_zero (hpos k)
    simpa [stageModulus] using hk
  let s (j : ℕ) := (feasible j).max' (hne j)
  have hs (j : ℕ) : s j ∈ feasible j := Finset.max'_mem _ _
  refine ⟨s, ?_, tendsto_atTop_atTop.mpr ?_, fun j ↦ (Finset.mem_filter.mp (hs j)).2 j le_rfl⟩
  · intro j k hjk
    obtain ⟨hsize, hbound⟩ := Finset.mem_filter.mp (hs j)
    apply (feasible k).le_max'
    exact Finset.mem_filter.mpr
      ⟨Finset.range_mono (Nat.succ_le_succ hjk) hsize, fun l hl ↦ hbound l (hjk.trans hl)⟩
  · intro m
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hf (stageModulus m)
    refine ⟨max m N, fun j hj ↦ (feasible j).le_max' m (Finset.mem_filter.mpr ⟨?_, ?_⟩)⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left m N).trans hj))
    · exact fun k hk ↦ hN k (((le_max_right m N).trans hj).trans hk)

/-- Use CRT for the offset from `a + 1`, so the next term is strictly larger than `a`
and the gap is at most the product of the moduli. -/
private theorem exists_next (m a : ℕ) :
    ∃ b : ℕ, a < b ∧ b ≤ a + stageModulus m ∧ ∀ i < m, primeSquare i ∣ i + 1 + b := by
  let r (i : ℕ) := primeSquare i - (i + 1 + (a + 1)) % primeSquare i
  have hn (i : ℕ) (_ : i ∈ Finset.range m) : primeSquare i ≠ 0 := (primeSquare_pos i).ne'
  have hc : (↑(Finset.range m) : Set ℕ).Pairwise
      (fun i j ↦ (primeSquare i).Coprime (primeSquare j)) := by
    intro i _ j _ hij
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
    exact Nat.coprime_pow_primes 2 2 (hp i) (hp j)
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.ne hij)
  let t := Nat.chineseRemainderOfFinset r primeSquare (Finset.range m) hn hc
  have ht : t.val < stageModulus m := Nat.chineseRemainderOfFinset_lt_prod r primeSquare hn hc
  refine ⟨a + 1 + t.val, by omega, by omega, fun i hi ↦ Nat.modEq_zero_iff_dvd.mp ?_⟩
  let x := i + 1 + (a + 1)
  rw [← add_assoc]
  calc
    x + t.val ≡ x + r i [MOD primeSquare i] :=
      (t.property i (Finset.mem_range.mpr hi)).add_left x
    _ ≡ x % primeSquare i + r i [MOD primeSquare i] :=
      (Nat.mod_modEq x (primeSquare i)).symm.add_right _
    _ = primeSquare i := by
      rw [add_comm, Nat.sub_add_cancel (Nat.mod_lt _ (primeSquare_pos i)).le]
    _ ≡ 0 [MOD primeSquare i] := Nat.modulus_modEq_zero

/--
Resolved true: All four formalized targets are proved by van Doorn and Tao (arXiv:2512.01087,
Theorems 1-3): every sequence with property P has density zero (densityZeroOfP), with the
density allowed to tend to zero arbitrarily slowly (arbitrarilySlowP); every sequence with
property Q has upper density at most 6/π^2 (upperDensityQ); and a squarefree sequence with
property Q has density exactly 6/π^2 (sharpDensityQ). erdosproblems.com/1102 (checked
2026-10-22) lists the problem as solved; whether 2^n ± 1 or n! ± 1 have property P is open there
and is not formalized (see gaps). This target holds: Theorem 1(ii): for any nowhere-zero
f : N -> N tending to infinity there is an infinite sequence with property P and
a_j / j <= f(j) for all j. Source:
van Doorn and Tao [vDTa25] (growth rates for P and Q), per erdosproblems.com/1102,
https://www.erdosproblems.com/1102; W. van Doorn and T. Tao, Growth rates of sequences governed
by the squarefree properties of its translates, arXiv:2512.01087 (2025),
https://arxiv.org/abs/2512.01087. Moved from `OpenConjectures/NumberTheory/ErdosProblem1102`.
-/
public theorem arbitrarilySlowP_holds : arbitrarilySlowP := by
  intro f hf hpos
  obtain ⟨s, hsMono, hsTop, hsBound⟩ := exists_stages f hf hpos
  choose next hlt hgap hdiv using exists_next
  let A : ℕ → ℕ := Nat.rec 0 (fun j a ↦ next (s (j + 1)) a)
  have hA_succ (j : ℕ) : A (j + 1) = next (s (j + 1)) (A j) := rfl
  have hA_bound (j : ℕ) : A j ≤ j * stageModulus (s j) := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      rw [hA_succ, Nat.succ_mul]
      exact (hgap _ _).trans (Nat.add_le_add_right
        (ih.trans (Nat.mul_le_mul_left _ (stageModulus_mono (hsMono (Nat.le_succ j))))) _)
  refine ⟨A, strictMono_nat_of_lt_succ (fun j ↦ hA_succ j ▸ hlt _ _), ?_, ?_⟩
  · intro n hn
    obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.mp hsTop n
    refine ((Finset.finite_toSet (Finset.range (J + 1))).image A).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hsf⟩
    refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    by_contra! hj
    have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hs_j : n ≤ s j := hJ j (by omega)
    cases j with
    | zero => omega
    | succ j =>
      rw [hA_succ] at hsf
      have hd := hdiv (s (j + 1)) (A j) (n - 1) (by omega)
      rw [hn'] at hd
      exact (Nat.squarefree_iff_prime_squarefree.mp hsf _
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)))
        (by simpa only [primeSquare, pow_two] using hd)
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hj), ← Nat.cast_mul, Nat.cast_le]
      calc
        A j ≤ j * stageModulus (s j) := hA_bound j
        _ ≤ j * f j := Nat.mul_le_mul_left j (hsBound j)
        _ = f j * j := Nat.mul_comm _ _

end MathlibExt.NumberTheory.ErdosProblem1102Wanted
