/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Erdős Problem 1102: upper density of property-Q sequences

For a strictly increasing sequence of natural numbers whose range has property Q, the upper
limit of the index divided by the sequence value is at most $6/\pi^2$. Property Q forces the
range to omit a residue class modulo each prime square. For any finite set of primes we use
Chinese remainder uniqueness to count the possible residue tuples in each block, then take
the Euler-product limit.

## References

* Wouter van Doorn and Terence Tao, *Growth rates of sequences governed by the squarefree
  properties of their translates*, Acta Arithmetica 224 (2026), 173–195, Theorem 2 (§1.2).
  https://doi.org/10.4064/aa251207-28-5
* An independent Lean formalization linked from Formal Conjectures is at
  https://github.com/Woett/Lean-files/blob/1e075c4f6e8a907b924647fa88238f978e941742/ErdosProblem1102PropertyQDensity.lean
-/

open Filter
open scoped Topology

namespace MathlibExt.NumberTheory.ErdosProblem1102Wanted

@[expose] public section

/-- `A` has property Q if there are infinitely many `n` such that, for every `a ∈ A` with
`a < n`, the sum `n + a` is squarefree. The same `n` must work for all such `a`. -/
def HasPropertyQ (A : Set ℕ) : Prop :=
  {n : ℕ | ∀ a ∈ A, a < n → Squarefree (n + a)}.Infinite

/-- Property-Q sequences have upper density at most `6 / π ^ 2`
(established). -/
def upperDensityQ : Prop :=
  ∀ (A : ℕ → ℕ) (_ : StrictMono A) (_ : HasPropertyQ (Set.range A)),
    limsup (fun j : ℕ ↦ (j / A j : ℝ)) atTop ≤ 6 / Real.pi ^ 2

end

-- If every residue is represented, a large good shift exceeds all the representatives.
private theorem exists_missing_residue {A : Set ℕ} (hQ : HasPropertyQ A) (p : ℕ)
    (hp : p.Prime) : ∃ r : ZMod (p ^ 2), ∀ a ∈ A, (a : ZMod (p ^ 2)) ≠ r := by
  classical
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_contra! h
  choose a ha hres using h
  obtain ⟨M, hM⟩ := (Set.finite_range a).bddAbove
  obtain ⟨n, hgood, hn⟩ := (hQ.sdiff (Set.finite_Iic M)).nonempty
  let r : ZMod (p ^ 2) := -(n : ZMod (p ^ 2))
  have hlt : a r < n := lt_of_le_of_lt (hM (Set.mem_range_self r)) (lt_of_not_ge hn)
  have hdiv : p ^ 2 ∣ n + a r := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, hres r, add_neg_cancel]
  exact Nat.squarefree_iff_prime_squarefree.mp (hgood _ (ha r) hlt) p hp
    (by simpa [pow_two] using hdiv)

-- Record the block index and the tuple of allowed residues for each index below `j`.
private theorem index_le_residue_count {A : ℕ → ℕ} (hA : StrictMono A)
    (s : Finset Nat.Primes) (r : ∀ p : Nat.Primes, ZMod ((p : ℕ) ^ 2))
    (hr : ∀ (p : Nat.Primes) (j : ℕ), (A j : ZMod ((p : ℕ) ^ 2)) ≠ r p) (j : ℕ) :
    j ≤ (A j / (∏ p ∈ s, (p : ℕ) ^ 2) + 1) * (∏ p ∈ s, ((p : ℕ) ^ 2 - 1)) := by
  classical
  let q (p : Nat.Primes) : ℕ := (p : ℕ) ^ 2
  let M := ∏ p ∈ s, q p
  let (p : Nat.Primes) : NeZero (q p) := ⟨pow_ne_zero _ p.prop.ne_zero⟩
  let R (p : s) := {z : ZMod (q p.1) // z ≠ r p.1}
  let f (i : Fin j) : Fin (A j / M + 1) × (∀ p : s, R p) :=
    (⟨A i / M, Nat.lt_succ_of_le (Nat.div_le_div_right (hA.monotone i.isLt.le))⟩,
      fun p ↦ ⟨(A i : ZMod (q p.1)), hr p.1 i⟩)
  have hf : Function.Injective f := by
    intro i k hik
    have hquot : A i / M = A k / M := congrArg (fun x ↦ x.1.val) hik
    have hcop : s.toList.Pairwise (fun p t ↦ (q p).Coprime (q t)) :=
      s.nodup_toList.imp (fun {p t} hpt ↦ Nat.coprime_pow_primes _ _ p.prop t.prop
        (Nat.Primes.coe_nat_injective.ne hpt))
    have hmod : A i ≡ A k [MOD M] := by
      rw [show M = (s.toList.map q).prod from (s.prod_map_toList q).symm]
      apply (Nat.modEq_list_map_prod_iff hcop).2
      intro p hp
      have heq : (A i : ZMod (q p)) = (A k : ZMod (q p)) :=
        congrArg (fun x ↦ (x.2 ⟨p, Finset.mem_toList.mp hp⟩).val) hik
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
    apply Fin.ext (hA.injective ?_)
    calc
      A i = A i % M + M * (A i / M) := (Nat.mod_add_div _ _).symm
      _ = A k % M + M * (A k / M) := by rw [hmod, hquot]
      _ = A k := Nat.mod_add_div _ _
  have hcard (p : s) : Fintype.card (R p) = q p.1 - 1 := by
    change Fintype.card {z : ZMod (q p.1) // ¬ z = r p.1} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_pi, hcard] at h
  rw [Finset.prod_coe_sort s (fun p ↦ q p - 1)] at h
  exact h

-- The loss from counting the final incomplete block vanishes as the sequence grows.
private theorem limsup_le_finite_product {A : ℕ → ℕ} (hA : StrictMono A)
    {M C : ℕ} (hM : 0 < M) (hcount : ∀ j, j ≤ (A j / M + 1) * C) :
    limsup (fun j : ℕ ↦ (j / A j : ℝ)) atTop ≤ (C : ℝ) / M := by
  have hlim : Tendsto (fun j : ℕ ↦ (C : ℝ) / M + C / A j) atTop (𝓝 ((C : ℝ) / M)) := by
    simpa only [add_zero, Function.comp_apply] using tendsto_const_nhds.add
      ((tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)).comp hA.tendsto_atTop)
  have hbound : ∀ᶠ j : ℕ in atTop, (j / A j : ℝ) ≤ (C : ℝ) / M + C / A j := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    have hpos : (0 : ℝ) < A j := by exact_mod_cast hj.trans_le (hA.id_le j)
    have hquot : ((A j / M : ℕ) : ℝ) ≤ (A j : ℝ) / M := by
      exact (le_div_iff₀ (by exact_mod_cast hM)).2 (by exact_mod_cast Nat.div_mul_le_self (A j) M)
    have hcount' : (j : ℝ) ≤ (((A j / M : ℕ) : ℝ) + 1) * C := by
      exact_mod_cast hcount j
    apply (div_le_iff₀ hpos).2
    calc
      (j : ℝ) ≤ (((A j / M : ℕ) : ℝ) + 1) * C := hcount'
      _ ≤ ((A j : ℝ) / M + 1) * C := by gcongr
      _ = ((C : ℝ) / M + C / A j) * A j := by field_simp
  have hco : IsCoboundedUnder (· ≤ ·) atTop (fun j : ℕ ↦ (j / A j : ℝ)) :=
    isCoboundedUnder_le_of_le atTop (x := 0) (fun _ ↦ by positivity)
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup hbound hco hlim.isBoundedUnder_le

private theorem tendsto_prime_square_product :
    Tendsto (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2)) atTop
      (𝓝 (6 / Real.pi ^ 2)) := by
  have hz := riemannZeta_eulerProduct_hasProd (s := (2 : ℂ)) (by norm_num)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [riemannZeta_two] at hz
  have hinv := hz.inv₀ (div_ne_zero (pow_ne_zero _ hpi) (by norm_num))
  have hcomplex : Tendsto (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, (1 - 1 / (p : ℂ) ^ 2)) atTop
      (𝓝 (6 / (Real.pi : ℂ) ^ 2)) := by
    simpa only [HasProd, SummationFilter.unconditional_filter, Complex.cpow_neg,
      Complex.cpow_two, one_div, inv_inv, inv_div] using hinv
  have hcast : Tendsto (fun s : Finset Nat.Primes ↦
      (algebraMap ℝ ℂ) (∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2))) atTop
      (𝓝 ((algebraMap ℝ ℂ) (6 / Real.pi ^ 2))) := by
    simp only [map_prod, map_sub, map_div₀, map_one, map_pow, map_natCast, map_ofNat]
    simpa only [Complex.coe_algebraMap] using hcomplex
  simpa only [Function.comp_def, Complex.coe_algebraMap, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp hcast

/--
Resolved true: All four formalized targets are proved by van Doorn and Tao (arXiv:2512.01087,
Theorems 1-3): every sequence with property P has density zero (densityZeroOfP), with the
density allowed to tend to zero arbitrarily slowly (arbitrarilySlowP); every sequence with
property Q has upper density at most 6/π^2 (upperDensityQ); and there exists a squarefree sequence
with property Q that has density exactly 6/π^2 (sharpDensityQ). A sparse subsequence can still have
squarefree terms and property Q while having density zero. erdosproblems.com/1102 (checked
2026-10-22) lists the problem as solved; whether 2^n ± 1 or n! ± 1 have property P is open there
and is not formalized (see gaps). This target holds: Theorem 2: every sequence with property Q
has upper density at most 6/pi^2. Source: van Doorn and Tao [vDTa25] (growth rates for P and Q),
per erdosproblems.com/1102, https://www.erdosproblems.com/1102; W. van Doorn and T. Tao, Growth
rates of sequences governed by the squarefree properties of its translates, arXiv:2512.01087
(2025), https://arxiv.org/abs/2512.01087. Moved from
`OpenConjectures/NumberTheory/ErdosProblem1102`.
-/
public theorem upperDensityQ_holds : upperDensityQ := by
  intro A hA hQ
  classical
  choose r hr using fun p : Nat.Primes ↦ exists_missing_residue hQ (p : ℕ) p.prop
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_prime_square_product
  intro s
  have hM : 0 < ∏ p ∈ s, (p : ℕ) ^ 2 := Finset.prod_pos fun p _ ↦ pow_pos p.prop.pos _
  have hbound := limsup_le_finite_product hA hM
    (index_le_residue_count hA s r (fun p j ↦ hr p (A j) (Set.mem_range_self j)))
  refine hbound.trans_eq ?_
  simp only [Nat.cast_prod, Nat.cast_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p _ ↦ ?_)
  have hp₁ : 1 ≤ (p : ℕ) ^ 2 := Nat.succ_le_of_lt (pow_pos p.prop.pos _)
  have hp₀ : ((p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  rw [Nat.cast_sub hp₁, Nat.cast_pow, Nat.cast_one, sub_div, div_self (pow_ne_zero _ hp₀)]

end MathlibExt.NumberTheory.ErdosProblem1102Wanted
