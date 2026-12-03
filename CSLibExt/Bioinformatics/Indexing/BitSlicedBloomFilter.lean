/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BloomFilterFalsePositive
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# False discoveries of a bit-sliced Bloom filter index

A bit-sliced Bloom filter index (BIGSI) stores, for each of `N` datasets, a Bloom filter of `m`
bits built with the same `η` hash functions `A^k → {0, …, m - 1}` on the dataset's finite set of
distinct `k`-mers, as column `j` of an `m × N` bit matrix `B`. A `k`-mer `x` is reported present
in dataset `j` when `B (h_t x) j` is set for every `t`. A query, given by its set `Q` of distinct
`k`-mers, is reported present in `j` when all of its `k`-mers are (exact search), or when at least
a chosen fraction `θ` of them are (approximate search).

## Main statement

`falseDiscoveries_bound` states, in one theorem:

* the index reports `x` present in dataset `j` exactly when the Bloom filter of `j` does, so every
  dataset whose `k`-mer set contains all of the query's `k`-mers is reported, by exact search and
  by approximate search with any fraction `θ ≤ 1`;
* let the hash functions be random on a probability space and `0 ≤ p ≤ 1`; suppose that for every
  query `k`-mer `x` and every dataset `j` holding none of the query's `k`-mers, the event "`x` is
  reported present in `j`" is measurable and has probability at most `p`, and that these events
  are mutually independent. Then the expected number `V` of datasets holding none of the query's
  `L` distinct `k`-mers but reported to contain the query (exact search) satisfies
  `E[V] ≤ N p ^ L`;
* under the same hypotheses, `N p ^ L_min = q_max` implies `E[V] ≤ q_max` for every query with
  at least `L_min` distinct `k`-mers; and, for `N > 0`, `q_max ≥ 0` and `L_min > 0`,
  `N p ^ L_min = q_max` holds iff `p = (q_max / N) ^ (1 / L_min)`;
* for `p > 0`, `m > 0` bits and `n = K_max > 0` inserted elements, a real number `κ > 0` of hash
  functions minimises the exponential approximation `(1 - exp (-κ' n / m)) ^ κ'` of the
  false-positive rate over real `κ' > 0` with minimum `p` iff `m = -n log p / (log 2) ^ 2` and
  `κ = -log p / log 2` (the standard Bloom filter optimum); and when `N > 0`, `q_max > 0`,
  `L_min > 0` and `N p ^ L_min = q_max`, these values are
  `-K_max log (q_max / N) / (L_min (log 2) ^ 2)` and `-log (q_max / N) / (L_min log 2)`.

## References

* P. Bradley, H. C. den Bakker, E. P. C. Rocha, G. McVean, Z. Iqbal, *Ultrafast search of all
  deposited bacterial and viral genomic data*, Nature Biotechnology 37 (2019), 152–159: Results
  (the description of the index, of its zero false-negative rate and of exact and inexact search)
  and Online Methods, sections "BIGSI construction and querying" and "Parameter choices".
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter

open Cslib.Algorithms.Lean MeasureTheory ProbabilityTheory Finset

universe u v

-- A bit-sliced Bloom filter index over the alphabet `A`: `η` hash functions on `k`-mers, shared
-- by all datasets, and the set of distinct `k`-mers of each of `N` datasets.
structure Index (A : Type u) (k m η N : ℕ) where
  -- The hash functions `h_1, …, h_η : A^k → {0, …, m - 1}`.
  hash : Fin η → (Fin k → A) → Fin m
  -- The set of distinct `k`-mers of each dataset.
  kmers : Fin N → Finset (Fin k → A)

namespace Index

variable {A : Type u} {k m η N : ℕ} (I : Index A k m η N)

-- The Bloom filter of dataset `j`: the empty filter with the shared hash functions, after
-- inserting the dataset's `k`-mers.
noncomputable def filter (j : Fin N) : BloomFilter (Fin k → A) m :=
  (BloomFilter.empty (List.ofFn I.hash)).insertAll (I.kmers j).toList

-- The `m × N` bit matrix whose column `j` is the bit vector of the filter of dataset `j`.
noncomputable def matrix : Matrix (Fin m) (Fin N) Bool := fun i j => (I.filter j).bits[i]

-- The index reports `x` present in dataset `j` when `B (h_t x) j` is set for every `t`, that is,
-- when entry `j` of the bitwise AND of the rows `h_1 x, …, h_η x` of `B` is set.
def reportsKmer (x : Fin k → A) (j : Fin N) : Prop :=
  ∀ t, I.matrix (I.hash t x) j = true

-- Exact search: a query with `k`-mer set `Q` is reported present in `j` when all of its
-- `k`-mers are.
def reportsQuery (Q : Finset (Fin k → A)) (j : Fin N) : Prop :=
  ∀ x ∈ Q, I.reportsKmer x j

open scoped Classical in
-- Approximate search: at least a fraction `θ` of the query's `k`-mers are reported present.
def reportsQueryApprox (θ : ℝ) (Q : Finset (Fin k → A)) (j : Fin N) : Prop :=
  θ * #Q ≤ #{x ∈ Q | I.reportsKmer x j}

open scoped Classical in
-- The number of datasets that hold none of the query's `k`-mers but are reported (by exact
-- search) to contain the query.
noncomputable def falseDiscoveries (Q : Finset (Fin k → A)) : ℕ :=
  #{j | Disjoint (I.kmers j) Q ∧ I.reportsQuery Q j}

theorem reportsKmer_iff_mayContain (x : Fin k → A) (j : Fin N) :
    I.reportsKmer x j ↔ (I.filter j).mayContain x = true := by
  rw [BloomFilter.mayContain_iff]
  simp only [reportsKmer, matrix, filter, BloomFilter.hashes_insertAll, BloomFilter.empty,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

theorem reportsKmer_of_mem {x : Fin k → A} {j : Fin N} (hx : x ∈ I.kmers j) :
    I.reportsKmer x j := by
  rw [reportsKmer_iff_mayContain, filter, BloomFilter.mayContain_insertAll_empty_iff]
  exact fun g hg => ⟨x, (Finset.mem_toList).2 hx, g, hg, rfl⟩

theorem reportsQuery_of_subset {Q : Finset (Fin k → A)} {j : Fin N} (hQ : Q ⊆ I.kmers j) :
    I.reportsQuery Q j :=
  fun _ hx => I.reportsKmer_of_mem (hQ hx)

theorem reportsQueryApprox_of_subset {Q : Finset (Fin k → A)} {j : Fin N} (hQ : Q ⊆ I.kmers j)
    {θ : ℝ} (hθ : θ ≤ 1) : I.reportsQueryApprox θ Q j := by
  classical
  unfold reportsQueryApprox
  rw [Finset.filter_true_of_mem fun x hx => I.reportsKmer_of_mem (hQ hx)]
  convert mul_le_of_le_one_left (Nat.cast_nonneg #Q) hθ

end Index

section FalseDiscoveries

variable {A : Type u} {k m η N : ℕ} {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω)
  [IsProbabilityMeasure μ] (h : Ω → Fin η → (Fin k → A) → Fin m)
  (S : Fin N → Finset (Fin k → A)) (Q : Finset (Fin k → A))

private theorem integral_falseDiscoveries_le {p : ℝ} (hp0 : 0 ≤ p)
    (hmeas : ∀ j, Disjoint (S j) Q → ∀ x ∈ Q,
      MeasurableSet {ω | (Index.mk (h ω) S).reportsKmer x j})
    (hfp : ∀ j, Disjoint (S j) Q → ∀ x ∈ Q,
      μ.real {ω | (Index.mk (h ω) S).reportsKmer x j} ≤ p)
    (hindep : iIndepSet (fun jx : {j // Disjoint (S j) Q} × Q =>
      {ω | (Index.mk (h ω) S).reportsKmer jx.2 jx.1}) μ) :
    ∫ ω, ((Index.mk (h ω) S).falseDiscoveries Q : ℝ) ∂μ ≤ N * p ^ #Q := by
  classical
  set D : Finset (Fin N) := {j | Disjoint (S j) Q} with hD
  set F : Fin N → Set Ω := fun j => {ω | (Index.mk (h ω) S).reportsQuery Q j} with hF
  have hFinter (j : Fin N) :
      F j = ⋂ x ∈ (univ : Finset Q), {ω | (Index.mk (h ω) S).reportsKmer (x : Fin k → A) j} := by
    ext ω
    simp [hF, Index.reportsQuery]
  have hFmeas (j : Fin N) (hj : j ∈ D) : MeasurableSet (F j) := by
    rw [hFinter]
    refine Finset.measurableSet_biInter _ fun x _ => ?_
    exact hmeas j (by simpa [hD] using hj) x x.2
  have hV : (fun ω => ((Index.mk (h ω) S).falseDiscoveries Q : ℝ)) =
      fun ω => ∑ j ∈ D, (F j).indicator 1 ω := by
    funext ω
    rw [Index.falseDiscoveries, ← Finset.filter_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr (by convert rfl) fun j _ => ?_
    by_cases hω : (Index.mk (h ω) S).reportsQuery Q j <;> simp [hF, hω]
  have hprob (j : Fin N) (hj : j ∈ D) : μ.real (F j) ≤ p ^ #Q := by
    have hj' : Disjoint (S j) Q := by simpa [hD] using hj
    have hind : iIndepSet (fun x : Q => {ω | (Index.mk (h ω) S).reportsKmer (x : Fin k → A) j})
        μ :=
      iIndepSet.precomp (g := fun x : Q => ((⟨j, hj'⟩ : {j // Disjoint (S j) Q}), x))
        (fun x y hxy => (Prod.mk.inj hxy).2) hindep
    rw [hFinter, measureReal_def, hind.meas_biInter, ENNReal.toReal_prod]
    calc ∏ x ∈ (univ : Finset Q),
          (μ {ω | (Index.mk (h ω) S).reportsKmer (x : Fin k → A) j}).toReal
        ≤ ∏ _x ∈ (univ : Finset Q), p :=
          Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
            fun x _ => hfp j hj' x x.2
      _ = p ^ #Q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hint (j : Fin N) (hj : j ∈ D) : Integrable ((F j).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hFmeas j hj)
  rw [hV, integral_finsetSum D hint]
  calc ∑ j ∈ D, ∫ ω, (F j).indicator 1 ω ∂μ
      = ∑ j ∈ D, μ.real (F j) :=
        Finset.sum_congr rfl fun j hj => integral_indicator_one (hFmeas j hj)
    _ ≤ ∑ _j ∈ D, p ^ #Q := Finset.sum_le_sum hprob
    _ = #D * p ^ #Q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * p ^ #Q := by
        gcongr
        simpa using Finset.card_le_univ D

end FalseDiscoveries

section ParameterChoice

private theorem pow_eq_iff_eq_rpow {N L : ℕ} {p q : ℝ} (hN : 0 < N) (hq : 0 ≤ q) (hL : 0 < L)
    (hp : 0 ≤ p) : N * p ^ L = q ↔ p = (q / N) ^ (1 / L : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [one_div]
  constructor
  · rintro rfl
    rw [mul_div_cancel_left₀ _ hN'.ne', Real.pow_rpow_inv_natCast hp hL.ne']
  · rintro rfl
    rw [Real.rpow_inv_natCast_pow (div_nonneg hq hN'.le) hL.ne', mul_div_cancel₀ _ hN'.ne']

-- The value of the exponential approximation at its minimiser `κ = (m / n) log 2`.
private theorem expApprox_at_optimum_eq_exp {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    BloomFilter.expApprox m n (m / n * Real.log 2) =
      Real.exp (-(Real.log 2) * (m / n * Real.log 2)) := by
  rw [BloomFilter.expApprox_at_optimum hm hn, Real.rpow_def_of_pos (by norm_num), one_div,
    Real.log_inv]

-- The minimiser of the exponential approximation over positive reals is unique.
private theorem eq_of_expApprox_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {κ : ℝ} (hκ : 0 < κ)
    (heq : BloomFilter.expApprox m n κ = BloomFilter.expApprox m n (m / n * Real.log 2)) :
    κ = m / n * Real.log 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := Real.exp (-κ * n / m) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := by
    rw [ht, Real.exp_lt_one_iff]
    have : 0 < κ * n / m := by positivity
    linarith [show -κ * n / m = -(κ * n / m) by ring]
  have hlogt : Real.log t = -κ * n / m := by rw [ht, Real.log_exp]
  rw [expApprox_at_optimum_eq_exp hm hn, BloomFilter.expApprox, ← ht,
    Real.rpow_def_of_pos (by linarith), Real.exp_eq_exp] at heq
  have hprod : Real.log t * Real.log (1 - t) = Real.log 2 ^ 2 := by
    have hκ' : κ = -Real.log t * m / n := by
      rw [hlogt]
      field_simp
    rw [hκ'] at heq
    have h2 : Real.log (1 - t) * (-Real.log t * m / n) * (n / m) =
        -Real.log 2 * (m / n * Real.log 2) * (n / m) := by rw [heq]
    field_simp at h2
    linarith
  have hhalf : t = 1 / 2 := (BloomFilter.log_mul_log_one_sub_eq_iff ht0 ht1).1 hprod
  have hlog : -κ * n / m = -Real.log 2 := by
    rw [← hlogt, hhalf, one_div, Real.log_inv]
  field_simp at hlog
  field_simp
  linarith

-- The standard Bloom filter optimum: a real number `κ > 0` of hash functions minimises the
-- exponential approximation for `m` bits and `n` elements, with minimum `p > 0`, iff
-- `m = -n log p / (log 2) ^ 2` and `κ = -log p / log 2`.
private theorem isOptimum_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {p : ℝ} (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) :
    (∀ κ' : ℝ, 0 < κ' → BloomFilter.expApprox m n κ ≤ BloomFilter.expApprox m n κ') ∧
        BloomFilter.expApprox m n κ = p ↔
      (m : ℝ) = -n * Real.log p / Real.log 2 ^ 2 ∧ κ = -Real.log p / Real.log 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hopt_pos : 0 < (m : ℝ) / n * Real.log 2 := by positivity
  constructor
  · rintro ⟨hmin, hval⟩
    have hle := BloomFilter.expApprox_optimal hm hn hκ
    have hge := hmin _ hopt_pos
    have hκopt := eq_of_expApprox_eq hm hn hκ (le_antisymm hge hle)
    rw [hκopt, expApprox_at_optimum_eq_exp hm hn] at hval
    have hlogp : Real.log p = -Real.log 2 * (m / n * Real.log 2) := by
      rw [← hval, Real.log_exp]
    rw [hκopt, hlogp]
    constructor <;> field_simp
  · rintro ⟨hmeq, hκeq⟩
    have hκopt : κ = m / n * Real.log 2 := by
      rw [hκeq, hmeq]
      field_simp
    refine ⟨fun κ' hκ' => hκopt ▸ BloomFilter.expApprox_optimal hm hn hκ', ?_⟩
    rw [hκopt, expApprox_at_optimum_eq_exp hm hn, hmeq]
    have : -Real.log 2 * (-n * Real.log p / Real.log 2 ^ 2 / n * Real.log 2) = Real.log p := by
      field_simp
    rw [this, Real.exp_log hp]

-- Substituting `p = (q_max / N) ^ (1 / L_min)` into the standard optimum.
private theorem optimum_formulas {N K L : ℕ} {p q : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hpq : N * p ^ L = q) :
    -K * Real.log p / Real.log 2 ^ 2 = -K * Real.log (q / N) / (L * Real.log 2 ^ 2) ∧
      -Real.log p / Real.log 2 = -Real.log (q / N) / (L * Real.log 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog : Real.log (q / N) = L * Real.log p := by
    rw [← hpq, mul_div_cancel_left₀ _ hN'.ne', Real.log_pow]
  rw [hlog]
  constructor <;> field_simp

end ParameterChoice

/-- **False discoveries of a bit-sliced Bloom filter index.** Let $A$ be an alphabet and let a
bit-sliced Bloom filter index summarise $N$ datasets, with finite $k$-mer sets
$S_j \subseteq A^k$, by Bloom filters of $m$ bits built with the same $\eta$ hash functions
$h_t : A^k \to \{0, \dots, m - 1\}$: column $j$ of the $m \times N$ bit matrix $B$ is the bit
vector of the filter obtained by inserting the elements of $S_j$ into the empty filter with these
hash functions. A $k$-mer $x$ is reported present in dataset $j$ when $B_{h_t(x), j} = 1$ for
every $t$. A query with set $Q$ of distinct $k$-mers is reported present in $j$ by exact search
when every $x \in Q$ is, and by approximate search with fraction $\theta$ when at least
$\theta |Q|$ of them are.

Let the hash functions depend on the outcome $\omega$ of a probability space $(\Omega, \mu)$,
with the datasets fixed, and let $0 \le p \le 1$. Let $D$ be the set of datasets $j$ with
$S_j \cap Q = \emptyset$, and for $j \in D$ and $x \in Q$ let $E_{j,x}$ be the event that $x$ is
reported present in $j$. Assume that every $E_{j,x}$ is measurable with $\mu(E_{j,x}) \le p$, and
that the family $(E_{j,x})_{(j,x) \in D \times Q}$ is mutually independent. Let $V$ be the number
of datasets $j \in D$ reported by exact search to contain the query. Then:

1. for every outcome, $x$ is reported present in $j$ if and only if the Bloom filter of $j$
   reports $x$ as possibly present; and if $Q \subseteq S_j$, the query is reported present in
   $j$ by exact search, and by approximate search with every fraction $\theta \le 1$;
2. $\mathbb{E}[V] \le N p^{|Q|}$;
3. for every natural number $L_{\min}$ and real $q_{\max}$: if $N p^{L_{\min}} = q_{\max}$ and
   $L_{\min} \le |Q|$, then $\mathbb{E}[V] \le q_{\max}$; and if $N > 0$, $q_{\max} \ge 0$ and
   $L_{\min} > 0$, then $N p^{L_{\min}} = q_{\max}$ if and only if
   $p = (q_{\max} / N)^{1 / L_{\min}}$;
4. for every natural number $K_{\max} > 0$, if $m > 0$ and $p > 0$, then a real $\kappa > 0$
   minimises the exponential approximation $(1 - e^{-\kappa' K_{\max} / m})^{\kappa'}$ of the
   false-positive rate over real $\kappa' > 0$, with minimum value $p$, if and only if
   $m = -K_{\max} \ln p / (\ln 2)^2$ and $\kappa = -\ln p / \ln 2$;
5. for all natural numbers $K_{\max}$ and $L_{\min}$ and every real $q_{\max}$, if $N > 0$,
   $q_{\max} > 0$, $L_{\min} > 0$ and $N p^{L_{\min}} = q_{\max}$, then
   $-K_{\max} \ln p / (\ln 2)^2 = -K_{\max} \ln(q_{\max} / N) / (L_{\min} (\ln 2)^2)$ and
   $-\ln p / \ln 2 = -\ln(q_{\max} / N) / (L_{\min} \ln 2)$.

Source: P. Bradley, H. C. den Bakker, E. P. C. Rocha, G. McVean, Z. Iqbal, *Ultrafast search of
all deposited bacterial and viral genomic data*, Nature Biotechnology 37 (2019), 152–159: Results
(the description of the index, of its zero false-negative rate and of exact and inexact search)
and Online Methods, sections "BIGSI construction and querying" and "Parameter choices". -/
theorem falseDiscoveries_bound {A : Type u} {k m η N : ℕ} {Ω : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → Fin η → (Fin k → A) → Fin m)
    (S : Fin N → Finset (Fin k → A)) (Q : Finset (Fin k → A)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1)
    (hmeas : ∀ j, Disjoint (S j) Q → ∀ x ∈ Q,
      MeasurableSet {ω | (Index.mk (h ω) S).reportsKmer x j})
    (hfp : ∀ j, Disjoint (S j) Q → ∀ x ∈ Q,
      μ.real {ω | (Index.mk (h ω) S).reportsKmer x j} ≤ p)
    (hindep : iIndepSet (fun jx : {j // Disjoint (S j) Q} × Q =>
      {ω | (Index.mk (h ω) S).reportsKmer jx.2 jx.1}) μ) :
    (∀ ω x j, (Index.mk (h ω) S).reportsKmer x j ↔
        ((Index.mk (h ω) S).filter j).mayContain x = true) ∧
      (∀ ω j, Q ⊆ S j → (Index.mk (h ω) S).reportsQuery Q j ∧
        ∀ θ : ℝ, θ ≤ 1 → (Index.mk (h ω) S).reportsQueryApprox θ Q j) ∧
      ∫ ω, ((Index.mk (h ω) S).falseDiscoveries Q : ℝ) ∂μ ≤ N * p ^ #Q ∧
      (∀ (Lmin : ℕ) (qmax : ℝ), (N * p ^ Lmin = qmax → Lmin ≤ #Q →
          ∫ ω, ((Index.mk (h ω) S).falseDiscoveries Q : ℝ) ∂μ ≤ qmax) ∧
        (0 < N → 0 ≤ qmax → 0 < Lmin →
          (N * p ^ Lmin = qmax ↔ p = (qmax / N) ^ (1 / Lmin : ℝ)))) ∧
      (∀ Kmax : ℕ, 0 < Kmax → 0 < m → 0 < p → ∀ κ : ℝ, 0 < κ →
        ((∀ κ' : ℝ, 0 < κ' →
            BloomFilter.expApprox m Kmax κ ≤ BloomFilter.expApprox m Kmax κ') ∧
            BloomFilter.expApprox m Kmax κ = p ↔
          (m : ℝ) = -Kmax * Real.log p / Real.log 2 ^ 2 ∧ κ = -Real.log p / Real.log 2)) ∧
      (∀ (Kmax Lmin : ℕ) (qmax : ℝ), 0 < N → 0 < qmax → 0 < Lmin → N * p ^ Lmin = qmax →
        -Kmax * Real.log p / Real.log 2 ^ 2 =
            -Kmax * Real.log (qmax / N) / (Lmin * Real.log 2 ^ 2) ∧
          -Real.log p / Real.log 2 = -Real.log (qmax / N) / (Lmin * Real.log 2)) := by
  have hbound := integral_falseDiscoveries_le μ h S Q hp0 hmeas hfp hindep
  refine ⟨fun ω x j => (Index.mk (h ω) S).reportsKmer_iff_mayContain x j,
    fun ω j hQ => ⟨(Index.mk (h ω) S).reportsQuery_of_subset hQ,
      fun θ hθ => (Index.mk (h ω) S).reportsQueryApprox_of_subset hQ hθ⟩,
    hbound, fun Lmin qmax => ⟨fun hpq hL => ?_, fun hN hq hL => pow_eq_iff_eq_rpow hN hq hL hp0⟩,
    fun Kmax hK hm hp κ hκ => isOptimum_iff hm hK hp hκ,
    fun Kmax Lmin qmax hN _ hL hpq => optimum_formulas hN hL hpq⟩
  calc ∫ ω, ((Index.mk (h ω) S).falseDiscoveries Q : ℝ) ∂μ ≤ N * p ^ #Q := hbound
    _ ≤ N * p ^ Lmin :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 hL) (Nat.cast_nonneg N)
    _ = qmax := hpq

end Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter
