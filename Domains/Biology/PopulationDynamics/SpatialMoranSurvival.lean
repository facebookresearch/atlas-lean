/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.PlanarTopology
public import MathlibExt.Probability.MarkovChain.HalfLineAbsorption
public import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Survival in the spatial death–birth Moran model

With unit death clocks, a resident and a mutant adjoining the same vacancy have reproductive
weights one and `r`. Summing over unlike oriented edges counts every possible parent once.
Normalizing by the total rate gives the embedded jump chain on finite mutant sets; no finite
population cutoff is imposed. On the integer line there are just two boundary edges, even for a
singleton, but their common mutant endpoint then has two resident neighbors instead of one.
-/

@[expose] public section

open Finset Filter Topology
open MathlibExt.Probability.BirthDeathChain

namespace Domains.Biology.PopulationDynamics.SpatialMoran

open StatMech.Lattice

private theorem lattice_ne_zero {d : ℕ} {v : Site d} (hv : v ∈ candFinset d 0) : v ≠ 0 := by
  rintro rfl
  rw [← neighborFinset_eq_candFinset, SimpleGraph.mem_neighborFinset] at hv
  exact (hypercubicLattice d).loopless _ hv

private theorem lattice_neg_mem {d : ℕ} {v : Site d} (hv : v ∈ candFinset d 0) :
    -v ∈ candFinset d 0 := by
  simpa only [← neighborFinset_eq_candFinset, SimpleGraph.mem_neighborFinset,
    hypercubicLattice_adj, Pi.zero_apply, Pi.neg_apply, zero_sub, Int.natAbs_neg] using hv

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- The total reproductive weight at `x` with mutants `A` and displacements `D` is the sum of
fitness `r` over mutant neighbors and fitness one over resident neighbors.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §3.
-/
noncomputable def neighborWeight (r : ℝ) (D : Finset V) (A : Finset V) (x : V) : ℝ :=
  ∑ v ∈ D, if x + v ∈ A then r else 1

/-- For a site with `i` resident and `j` mutant neighbors, the respective rates of flipping from
resident to mutant and from mutant to resident are `jr/(i+jr)` and `i/(i+jr)` for unit death
clocks and positive fitness `r`. Division by zero is totalized to zero for an empty neighborhood.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §3.
-/
noncomputable def flipRates (r : ℝ) (i j : ℕ) : ℝ × ℝ :=
  (j * r / (i + j * r), i / (i + j * r))

/-- Summing the individual parent rates over the two neighbor types gives `flipRates r i j`,
where `i` counts resident neighbors and `j` counts mutant neighbors. The identity holds even
for totalized division; for positive fitness and nonempty `D`, these are unit-clock flip rates.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §3.
-/
theorem flipRates_eq_sums (r : ℝ) (D A : Finset V) (x : V) :
    flipRates r (D.filter (fun v => x + v ∉ A)).card (D.filter (fun v => x + v ∈ A)).card =
      (∑ v ∈ D with x + v ∈ A, r / neighborWeight r D A x,
       ∑ v ∈ D with x + v ∉ A, 1 / neighborWeight r D A x) := by
  simp [neighborWeight, sum_ite, flipRates, nsmul_eq_mul, div_eq_mul_inv, add_comm, mul_assoc]

/-- For a mutant at `x` and a direction `v` ending at a resident, sum the two possible jump
payoffs weighted by `r/W(x+v)` and `1/W(x)`, where `W` sums the neighboring fitnesses. An edge
to another mutant contributes zero. Division at zero is totalized.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §6.1.
-/
noncomputable def edgeScore (r : ℝ) (D A : Finset V) (f : Finset V → ℝ)
    (x v : V) : ℝ :=
  if x + v ∈ A then 0 else
    r / neighborWeight r D A (x + v) * f (insert (x + v) A) +
      1 / neighborWeight r D A x * f (A.erase x)

/-- The change-rate-weighted sum of a payoff `f` over possible next mutant sets. For each
mutant `x` and resident neighbor `y=x+v`, count the gain of `y` at rate `r/W(y)` and loss of
`x` at rate `1/W(x)`, where `W` sums neighbor fitness. For the model, `D` is the symmetric set
of nearest-neighbor displacements and mutant fitness `r` is positive.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §§3, 6.1.
-/
noncomputable def jumpScore (r : ℝ) (D A : Finset V) (f : Finset V → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ v ∈ D, edgeScore r D A f x v

/-- Extinction within `t` changes of the mutant set. At time zero this is the indicator of the
empty set, which absorbs. Otherwise average the preceding horizon's payoff with the normalized
flip rates. The probabilistic interpretation uses positive fitness and lattice neighbors in
positive dimension; the recursion totalizes a zero denominator to zero.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §§2.4, 3, 4.3.
-/
noncomputable def extinctionWithin (r : ℝ) (D : Finset V) : ℕ → Finset V → ℝ
  | 0, A => if A = ∅ then 1 else 0
  | t + 1, A => if A = ∅ then 1 else
      jumpScore r D A (extinctionWithin r D t) / jumpScore r D A (fun _ => 1)

/-- Starting from a finite mutant set `A`, survival is one minus the supremum of the
probabilities of reaching the empty set by a finite jump count. For the lattice process `D`
contains all signed coordinate steps, the dimension is positive, and `r > 0`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §§2.4, 3, 4.3.
-/
noncomputable def survival (r : ℝ) (D A : Finset V) : ℝ :=
  1 - ⨆ t, extinctionWithin r D t A

private theorem singleton_weight (r : ℝ) (D : Finset V) (x : V) :
    neighborWeight r D {0} x = D.card + (if -x ∈ D then r - 1 else 0) := by
  have aux (v : V) : (if x + v ∈ ({0} : Finset V) then r else 1) =
      1 + (if v = -x then r - 1 else 0) := by
    by_cases hv : v = -x
    · simp [hv]
    · have h : x + v ≠ 0 := fun e => hv (eq_neg_of_add_eq_zero_right e)
      simp [hv, h]
  simp only [neighborWeight, aux, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq']

/-- For a singleton mutant at the origin, the probability of surviving the first change is
`2dr/((2d-1)+(2d+1)r)`.

* `d ≥ 1` is the dimension of the integer lattice.
* `r > 0` is the mutant fitness; resident fitness and the death rate are one.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §6.2, equation (6.3),
for advantageous fitness. The extension to neutral and disadvantageous fitness is derived here.
-/
theorem survive_first_jump (d : ℕ) (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    1 - extinctionWithin r (candFinset d 0) 1 {0} =
      2 * (d : ℝ) * r / ((2 * d - 1) + (2 * d + 1) * r) := by
  let D := candFinset d 0
  have h0 : (0 : Fin d → ℤ) ∉ D := fun h => lattice_ne_zero h rfl
  have hn : (D.card : ℝ) = 2 * d := by exact_mod_cast card_candFinset d 0
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w0 : neighborWeight r D {0} 0 = 2 * d := by simp [singleton_weight, h0, hn]
  have w (v) (hv : v ∈ D) : neighborWeight r D {0} v = 2 * d - 1 + r := by
    rw [singleton_weight, ite_eq_left (lattice_neg_mem hv), hn]; ring
  have e0 (v) (hv : v ∈ D) : edgeScore r D {0} (extinctionWithin r D 0) 0 v = 1 / (2 * d) := by
    simp [edgeScore, lattice_ne_zero hv, extinctionWithin, w0]
  have e1 (v) (hv : v ∈ D) : edgeScore r D {0} (fun _ => 1) 0 v =
      r / (2 * d - 1 + r) + 1 / (2 * d) := by
    simp [edgeScore, lattice_ne_zero hv, w0, w v hv]
  change 1 - extinctionWithin r D 1 {0} = _
  rw [extinctionWithin, ite_eq_right (singleton_ne_empty _)]
  simp only [jumpScore, sum_singleton]
  rw [sum_congr rfl e0, sum_congr rfl e1]
  simp only [sum_const, nsmul_eq_mul, hn]
  have hD : 0 < 2 * (d : ℝ) := by linarith
  have hw : 0 < 2 * (d : ℝ) - 1 + r := by linarith
  let m : ℝ := 2 * d
  change 1 - m * (1 / m) / (m * (r / (m - 1 + r) + 1 / m)) = m * r / (m - 1 + (m + 1) * r)
  have hm : m * (1 / m) = 1 := by rw [one_div, mul_inv_cancel₀ hD.ne']
  have hs : 0 < m - 1 + (m + 1) * r := by dsimp [m]; nlinarith
  have ht : m * (r / (m - 1 + r) + 1 / m) = (m - 1 + (m + 1) * r) / (m - 1 + r) := by
    rw [mul_add m (r / (m - 1 + r)) (1 / m), hm]
    apply (eq_div_iff (show m - 1 + r ≠ 0 from hw.ne')).2
    rw [add_mul, one_mul, mul_assoc m, div_mul_cancel₀ _ hw.ne']
    ring
  rw [hm, ht, one_div_div]
  apply (eq_div_iff hs.ne').2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hs.ne']
  ring

/-- On the integer line the two nearest-neighbor steps are `-1` and `1`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.
-/
def lineDirections : Finset ℤ := {-1, 1}

/-- The interval of `n` integer sites starting at `a` is `[a,a+n)`; for `n=0` it is empty.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §§4.3–4.4.
-/
def mutantInterval (a : ℤ) (n : ℕ) : Finset ℤ := Ico a (a + n)

private theorem interval_empty (a : ℤ) : mutantInterval a 0 = ∅ := by simp [mutantInterval]

private theorem interval_ne (a : ℤ) (k : ℕ) : mutantInterval a (k + 1) ≠ ∅ := by
  apply Finset.nonempty_iff_ne_empty.mp
  exact ⟨a, by simp [mutantInterval]⟩

private theorem line_weight (r : ℝ) (A : Finset ℤ) (x : ℤ) : neighborWeight r lineDirections A x =
    (if x - 1 ∈ A then r else 1) + (if x + 1 ∈ A then r else 1) := by
  simp [neighborWeight, lineDirections, sub_eq_add_neg, show (-1 : ℤ) ≠ 1 by decide]

private theorem interval_score (r : ℝ) (a : ℤ) (k : ℕ) (f : Finset ℤ → ℝ) :
    jumpScore r lineDirections (mutantInterval a (k + 1)) f =
      r / (1 + r) * (f (mutantInterval (a - 1) (k + 2)) + f (mutantInterval a (k + 2))) +
      1 / (if k = 0 then 2 else 1 + r) *
        (f (mutantInterval (a + 1) k) + f (mutantInterval a k)) := by
  let A := mutantInterval a (k + 1)
  let b := a + (k : ℤ)
  have mem (x : ℤ) : x ∈ A ↔ a ≤ x ∧ x ≤ b := by
    simp only [A, b, mutantInterval, mem_Ico, Nat.cast_add, Nat.cast_one]; omega
  have ha := (mem a).2 (by dsimp [b]; omega)
  have hb := (mem b).2 (by dsimp [b]; omega)
  have hL : insert (a - 1) A = mutantInterval (a - 1) (k + 2) := by
    ext z; simp only [mem_insert, mem, mutantInterval, mem_Ico, Nat.cast_add, Nat.cast_ofNat];
    dsimp [b]; omega
  have hR : insert (b + 1) A = mutantInterval a (k + 2) := by
    ext z; simp only [mem_insert, mem, mutantInterval, mem_Ico, Nat.cast_add, Nat.cast_ofNat];
    dsimp [b]; omega
  have hEl : A.erase a = mutantInterval (a + 1) k := by
    ext z; simp only [mem_erase, mem, mutantInterval, mem_Ico]; dsimp [b]; omega
  have hEr : A.erase b = mutantInterval a k := by
    ext z; simp only [mem_erase, mem, mutantInterval, mem_Ico]; dsimp [b]; omega
  have wl : neighborWeight r lineDirections A (a - 1) = 1 + r := by
    rw [line_weight]; simp only [mem]; dsimp [b]; split_ifs <;> first | omega | rfl
  have wr : neighborWeight r lineDirections A (b + 1) = 1 + r := by
    rw [line_weight]; simp only [mem]; dsimp [b]; split_ifs <;> first | omega | ring
  have wa : neighborWeight r lineDirections A a = if k = 0 then 2 else 1 + r := by
    rw [line_weight]; simp only [mem]; dsimp [b]; split_ifs <;> first | omega | ring
  have wb : neighborWeight r lineDirections A b = if k = 0 then 2 else 1 + r := by
    rw [line_weight]; simp only [mem]; dsimp [b]; split_ifs <;> first | omega | ring
  let L := r / (1 + r) * f (mutantInterval (a - 1) (k + 2)) +
    1 / (if k = 0 then 2 else 1 + r) * f (mutantInterval (a + 1) k)
  let R := r / (1 + r) * f (mutantInterval a (k + 2)) +
    1 / (if k = 0 then 2 else 1 + r) * f (mutantInterval a k)
  have terms (x : ℤ) (hx : x ∈ A) : (∑ v ∈ lineDirections, edgeScore r lineDirections A f x v) =
      (if x = a then L else 0) + (if x = b then R else 0) := by
    have hx' := (mem x).1 hx
    simp only [lineDirections, sum_insert (show (-1 : ℤ) ∉ ({1} : Finset ℤ) by decide),
      sum_singleton]
    change edgeScore r lineDirections A f x (-1) + edgeScore r lineDirections A f x 1 = _
    congr 1
    · by_cases e : x = a
      · subst x
        have hn : a - 1 ∉ A := fun h => by have := (mem _).1 h; omega
        simp [edgeScore, ← sub_eq_add_neg, hn, wl, wa, hL, hEl, L]
      · have hm : x - 1 ∈ A := (mem _).2 (by omega)
        simp [edgeScore, ← sub_eq_add_neg, hm, e]
    · by_cases e : x = b
      · subst x
        have hn : b + 1 ∉ A := fun h => by have := (mem _).1 h; omega
        simp [edgeScore, hn, wr, wb, hR, hEr, R]
      · have hm : x + 1 ∈ A := (mem _).2 (by omega)
        simp [edgeScore, hm, e]
  change (∑ x ∈ A, ∑ v ∈ lineDirections, edgeScore r lineDirections A f x v) = _
  rw [sum_congr rfl terms, sum_add_distrib]
  simp only [sum_ite_eq', ha, hb, ite_true]
  dsimp [L, R]; ring

/-- The interval-size chain's up probability at size `k+1` is `2r/(1+3r)` if `k=0`, and
`r/(1+r)` otherwise. The biological regime is positive mutant fitness `r`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.3.
-/
noncomputable def intervalUp (r : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2 * r / (1 + 3 * r) else r / (1 + r)

/-- For positive fitness `r`, starting from any interval of `n` sites beginning at `a`, the
probability of extinction by jump `t` is that of the half-line walk with up weights `intervalUp`.
This includes the empty initial interval. In particular, its reduction does not assume that the
size of an arbitrary higher-dimensional configuration is a Markov chain.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.3; derived for finite horizons.
-/
theorem extinctionWithin_interval {r : ℝ} (hr : 0 < r) (t n : ℕ) (a : ℤ) :
    extinctionWithin r lineDirections t (mutantInterval a n) =
      hitZeroWithin (intervalUp r) t n := by
  induction t generalizing n a with
  | zero => cases n <;> simp [extinctionWithin, hitZeroWithin, interval_empty, interval_ne]
  | succ t ih =>
    cases n with
    | zero => simp [extinctionWithin, hitZeroWithin, interval_empty]
    | succ k =>
      rw [extinctionWithin, ite_eq_right (interval_ne a k), interval_score, interval_score]
      simp only [ih, hitZeroWithin, intervalUp]
      have h1 : 0 < 1 + r := by linarith
      have h3 : 0 < 1 + 3 * r := by linarith
      split_ifs with hk
      · have h : 0 < r / (1 + r) * (1 + 1) + 1 / (2 : ℝ) * (1 + 1) := by positivity
        field_simp [h.ne', h1.ne', h3.ne']
        ring
      · have h : 0 < r / (1 + r) * (1 + 1) + 1 / (1 + r) * (1 + 1) := by positivity
        field_simp [h.ne', h1.ne']
        ring

private noncomputable def profile (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (r + 1) / (3 * r - 1) * r⁻¹ ^ k

private theorem profile_harmonic {r : ℝ} (hr : 1 < r) (k : ℕ) :
    profile r (k + 1) = intervalUp r k * profile r (k + 2) +
      (1 - intervalUp r k) * profile r k := by
  have hr0 : 0 < r := by linarith
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < 3 * r - 1 := by linarith
  have h3 : 0 < 1 + 3 * r := by linarith
  cases k with
  | zero =>
    let s := (r + 1) / (3 * r - 1)
    have hsc : s * (3 * r - 1) = r + 1 := div_mul_cancel₀ _ h2.ne'
    change s * r⁻¹ ^ 0 = (2 * r / (1 + 3 * r)) * (s * r⁻¹ ^ 1) + (1 - 2 * r / (1 + 3 * r)) * 1
    simp only [pow_zero, pow_one, mul_one]
    calc
      s = (2 * s + (1 + r)) / (1 + 3 * r) := (eq_div_iff h3.ne').2 (by linarith only [hsc])
      _ = _ := by field_simp [hr0.ne', h3.ne']; ring
  | succ k =>
    simp only [profile, intervalUp, Nat.succ_ne_zero, ite_false, pow_succ]
    field_simp [hr0.ne', h1.ne', h2.ne']
    ring

private theorem extinction_limit {r : ℝ} (hr : 1 < r) (n : ℕ) (a : ℤ) :
    Tendsto (fun t => extinctionWithin r lineDirections t (mutantInterval a n)) atTop
      (𝓝 (profile r n)) ∧
      (⨆ t, extinctionWithin r lineDirections t (mutantInterval a n)) = profile r n := by
  simp only [extinctionWithin_interval (by linarith : 0 < r)]
  apply tendsto_hitZeroWithin_of_harmonic _ _ rfl _ (profile_harmonic hr)
  · intro k
    unfold intervalUp
    split <;> constructor <;> first | positivity | apply (div_le_one _).2 <;> linarith
  · intro k; cases k with
    | zero => norm_num [profile]
    | succ k => have : 0 < 3 * r - 1 := by linarith
                have : 0 < r := by linarith
                dsimp [profile]; positivity
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r⁻¹)
      (inv_lt_one_of_one_lt₀ hr)).const_mul ((r + 1) / (3 * r - 1))
    simpa only [mul_zero, Function.comp_def, profile] using h

/-- For advantageous mutant fitness `r > 1`, starting with the `k+1` consecutive integer sites
beginning at `a`, eventual extinction has probability `(r+1)/(3r-1) · (1/r)^k`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.4, equation (4.3).
-/
theorem extinction_interval {r : ℝ} (hr : 1 < r) (a : ℤ) (k : ℕ) :
    (⨆ t, extinctionWithin r lineDirections t (mutantInterval a (k + 1))) =
      (r + 1) / (3 * r - 1) * r⁻¹ ^ k := by
  exact (extinction_limit hr (k + 1) a).2

/-- From a singleton at any integer site `a`, the probability of survival for advantageous
fitness `r > 1` is `2(r-1)/(3r-1)`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.3, equation (4.2).
-/
theorem survival_singleton {r : ℝ} (hr : 1 < r) (a : ℤ) :
    survival r lineDirections {a} = 2 * (r - 1) / (3 * r - 1) := by
  have h : mutantInterval a 1 = {a} := by
    ext z; simp only [mutantInterval, mem_Ico, Nat.cast_one, mem_singleton]; omega
  rw [survival, ← h, extinction_interval hr a 0, pow_zero, mul_one]
  have hden : 0 < 3 * r - 1 := by linarith
  apply (eq_div_iff hden.ne').2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
  ring

/-- For any integer starting site, fitness `1+β` with `β>0` gives survival `2β/(2+3β)`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.3, equation (4.2).
-/
theorem survival_singleton_advantage {β : ℝ} (hβ : 0 < β) (a : ℤ) :
    survival (1 + β) lineDirections {a} = 2 * β / (2 + 3 * β) := by
  rw [survival_singleton (by linarith : 1 < 1 + β)]
  congr 1 <;> ring

/-- On the integer line, as positive selective advantage `β` decreases to zero the singleton
survival probability divided by `β` tends to one. As `β` tends to infinity, survival tends to
`2/3`. The initial mutant can be at any integer site `a`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.3 following (4.2).
-/
theorem survival_selection_limits (a : ℤ) :
    Tendsto (fun β : ℝ => survival (1 + β) lineDirections {a} / β) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun β : ℝ => survival (1 + β) lineDirections {a}) atTop (𝓝 (2 / 3)) := by
  constructor
  · have h : Tendsto (fun β : ℝ => 2 / (2 + 3 * β)) (𝓝[>] 0) (𝓝 (2 / (2 + 3 * (0 : ℝ)))) :=
      (tendsto_const_nhds.div (tendsto_const_nhds.add
        (tendsto_const_nhds.mul nhdsWithin_le_nhds)) (by norm_num))
    norm_num at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [survival_singleton_advantage hβ]; field_simp [hβ.ne']
  · have h : Tendsto (fun β : ℝ => 2 / (2 * β⁻¹ + 3)) atTop (𝓝 (2 / (2 * (0 : ℝ) + 3))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).add
        tendsto_const_nhds) (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [survival_singleton_advantage hβ]
    have hp : 0 < 2 * β⁻¹ + 3 := by positivity
    have hq : 0 < 2 + 3 * β := by positivity
    field_simp [hβ.ne', hp.ne', hq.ne']

open MeasureTheory

/-- The extinction probability from an interval of the current size is a martingale, with no
restriction on the initial distribution.

* The measure is finite.
* `r > 1` is the mutant fitness.
* The size process `X` is adapted to the given discrete-time filtration.
* For every test function bounded in absolute value by one, its one-step conditional mean is the
  interval-size transition average: zero absorbs, with up probability `2r/(1+3r)` at one and
  `r/(1+r)` above one.

Sources: derived here from Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §§4.3–4.4,
and the harmonic-function martingale principle (Durrett, *Probability: Theory and Examples*).
-/
theorem interval_extinction_martingale {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℕ} {r : ℝ} (hr : 1 < r)
    (hX : Adapted ℱ X) (hstep : ∀ t (g : ℕ → ℝ), (∀ k, |g k| ≤ 1) →
      μ[fun ω => g (X (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω => halfLineMean (intervalUp r) g (X t ω)) :
    Martingale (fun t ω => ⨆ j, extinctionWithin r lineDirections j
      (mutantInterval 0 (X t ω))) ℱ μ := by
  simp only [(extinction_limit hr _ _).2]
  apply martingale_halfLine_of_harmonic hX _ hstep (profile_harmonic hr)
  intro k
  cases k with
  | zero => norm_num [profile]
  | succ k =>
    have hr0 : 0 < r := by linarith
    have hd : 0 < 3 * r - 1 := by linarith
    have hratio : (r + 1) / (3 * r - 1) ≤ 1 := (div_le_one hd).2 (by linarith)
    have hpow : r⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hr).le
    simp only [profile, abs_of_nonneg (by positivity : 0 ≤ (r + 1) / (3 * r - 1) * r⁻¹ ^ k)]
    exact (mul_le_of_le_one_right (by positivity) hpow).trans hratio

/-- The oriented interfaces of the finite mutant set `A` are the nearest-neighbor pairs `(x,y)`
with `x` in `A` and `y` outside `A`. Each unlike edge is counted only from its mutant end.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §§2.1, 2.4.
-/
def voterInterfaces {d : ℕ} (A : Finset (Site d)) : Finset (Site d × Site d) :=
  A.biUnion fun x => ((candFinset d x) \ A).image (Prod.mk x)

private theorem mem_interfaces {d : ℕ} {A : Finset (Site d)} {x y : Site d} :
    (x, y) ∈ voterInterfaces A ↔ x ∈ A ∧ y ∈ candFinset d x ∧ y ∉ A := by
  simp [voterInterfaces]

private theorem interfaces_nonempty {d : ℕ} (hd : 0 < d) {A : Finset (Site d)} (hA : A.Nonempty) :
    (voterInterfaces A).Nonempty := by
  let i : Fin d := ⟨0, hd⟩
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image (fun z => z i) hA
  let y := candMap d x (i, true)
  refine ⟨(x, y), mem_interfaces.mpr ⟨hx, mem_candFinset_of_adj d x y (adj_candMap d x _), ?_⟩⟩
  intro hy
  have h := hmax y hy
  simpa [y, candMap, shift] using h

/-- Rate-weighted sum of gain and loss payoffs for the biased voter model on `ℤᵈ`. Each unlike
edge `(x,y)` contributes `r/(2d)` times the gain payoff at `A ∪ {y}` and `1/(2d)` times the
loss payoff at `A ∖ {x}`. The algebraic sum is zero for an empty interface.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §§2.1, 2.4.
-/
noncomputable def voterJumpScore {d : ℕ} (r : ℝ) (A : Finset (Site d))
    (gain loss : Finset (Site d) → ℝ) : ℝ :=
  ∑ e ∈ voterInterfaces A, r / (2 * d) * gain (insert e.2 A) + 1 / (2 * d) * loss (A.erase e.1)

private theorem voterScore_card {d : ℕ} (r : ℝ) (A : Finset (Site d)) (g l : ℕ → ℝ) :
    voterJumpScore r A (fun S => g S.card) (fun S => l S.card) =
      (voterInterfaces A).card / (2 * (d : ℝ)) * (r * g (A.card + 1) + l (A.card - 1)) := by
  unfold voterJumpScore
  calc
    _ = ∑ _e ∈ voterInterfaces A,
        r / (2 * d) * g (A.card + 1) + 1 / (2 * d) * l (A.card - 1) := by
      apply sum_congr rfl
      rintro ⟨x, y⟩ he
      obtain ⟨hx, _, hy⟩ := mem_interfaces.mp he
      simp only [card_insert_of_notMem hy, card_erase_of_mem hx]
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- For a finite configuration, writing `B` for its number of unlike nearest-neighbor edges,
the total gain rate is `rB/(2d)` and the total loss rate is `B/(2d)` (both zero for `B = 0`).
These identities also hold with totalized division at `d = 0` and for arbitrary real weights.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §§2.1, 2.4; the algebraic
extension is derived here.
-/
theorem voter_lattice_rates {d : ℕ} (r : ℝ) (A : Finset (Site d)) :
    voterJumpScore r A (fun _ => 1) (fun _ => 0) = r * (voterInterfaces A).card / (2 * d) ∧
    voterJumpScore r A (fun _ => 0) (fun _ => 1) = (voterInterfaces A).card / (2 * (d : ℝ)) := by
  constructor
  · calc
      _ = _ := voterScore_card r A (fun _ => 1) (fun _ => 0)
      _ = _ := by ring
  · simpa using voterScore_card r A (fun _ => 0) (fun _ => 1)

private theorem voter_card_average {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    {A : Finset (Site d)} (hA : A.Nonempty) (g l : ℕ → ℝ) :
    voterJumpScore r A (fun S => g S.card) (fun S => l S.card) /
        voterJumpScore r A (fun _ => 1) (fun _ => 1) =
      r / (1 + r) * g (A.card + 1) + (1 - r / (1 + r)) * l (A.card - 1) := by
  have hb : 0 < (voterInterfaces A).card := card_pos.mpr (interfaces_nonempty hd hA)
  have hc : 0 < (voterInterfaces A).card / (2 * (d : ℝ)) := by positivity
  rw [voterScore_card, voterScore_card r A (fun _ => 1) (fun _ => 1),
    mul_div_mul_left _ _ hc.ne', mul_one, add_comm r 1]
  have hden : 1 + r ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- The probability that the next change grows the biased-voter configuration is `r/(1+r)`,
regardless of its shape or size.

* The dimension `d` is positive.
* Mutant fitness `r` is positive, with resident fitness one.
* The finite initial mutant configuration `A` is nonempty.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §2.4; the extension to all
positive fitnesses is derived here.
-/
theorem voter_growth_probability {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    {A : Finset (Site d)} (hA : A.Nonempty) :
    voterJumpScore r A (fun _ => 1) (fun _ => 0) / voterJumpScore r A (fun _ => 1) (fun _ => 1) =
      r / (1 + r) := by
  simpa using voter_card_average hd hr hA (fun _ => 1) (fun _ => 0)

/-- Extinction within `t` jumps of the biased voter process on finite lattice configurations:
at time zero this is the indicator of the empty set, which absorbs. Otherwise take the jump-rate
average of the previous horizon after each possible gain or loss. Its probability interpretation
uses positive dimension and positive fitness; the recursion totalizes zero denominators.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §§2.1, 2.4.
-/
noncomputable def voterExtinctionWithin {d : ℕ} (r : ℝ) : ℕ → Finset (Site d) → ℝ
  | 0, A => if A = ∅ then 1 else 0
  | t + 1, A => if A = ∅ then 1 else
      voterJumpScore r A (voterExtinctionWithin r t) (voterExtinctionWithin r t) /
        voterJumpScore r A (fun _ => 1) (fun _ => 1)

/-- At every finite horizon `t`, extinction from any finite set of mutant sites has the same
probability as hitting zero from its cardinality in the walk with up probability `r/(1+r)`.
This includes the empty set and disconnected configurations.

* The dimension `d` is positive.
* Mutant fitness `r` is positive, with resident fitness one.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §2.4; finite-horizon form and
extension to all positive fitnesses derived here.
-/
theorem voterExtinctionWithin_eq_size {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    (t : ℕ) (A : Finset (Site d)) :
    voterExtinctionWithin r t A = hitZeroWithin (fun _ => r / (1 + r)) t A.card := by
  induction t generalizing A with
  | zero => simp [voterExtinctionWithin, hitZeroWithin]
  | succ t ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [voterExtinctionWithin, hitZeroWithin]
    · have he : @voterExtinctionWithin d r t =
          fun S => hitZeroWithin (fun _ => r / (1 + r)) t S.card := funext ih
      rw [voterExtinctionWithin, ite_eq_right hA.ne_empty, he, voter_card_average hd hr hA]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hA).ne'
      simp [hk, hitZeroWithin]

/-- For the biased voter comparison in any positive dimension, its embedded size walk uses up
probability `r/(1+r)` at *every* positive size. For fitness `r > 1` and initial size `n`, its
eventual extinction probability is `(1/r)^n`, including the empty initial state.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §2.4, (2.2)–(2.3).
-/
theorem voter_size_extinction {r : ℝ} (hr : 1 < r) (n : ℕ) :
    (⨆ t, hitZeroWithin (fun _ => r / (1 + r)) t n) = r⁻¹ ^ n := by
  have hr0 : 0 < r := by linarith
  have hd : 0 < 1 + r := by linarith
  apply (tendsto_hitZeroWithin_of_harmonic (f := fun k => r⁻¹ ^ k) _ _ (pow_zero _) _ _ n).2
  · intro k; exact ⟨div_pos hr0 hd, (div_le_one hd).2 (by linarith)⟩
  · intro k; positivity
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)
  · intro k; simp only [pow_succ]; field_simp [hr0.ne', hd.ne']; ring

/-- The eventual extinction probability from any finite biased-voter configuration `A` is
`(1/r)^|A|`, hence one from the empty configuration.

* The integer lattice has positive dimension `d`.
* Mutant fitness `r` exceeds the unit resident fitness.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §2.4, (2.2).
-/
theorem voter_lattice_extinction {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 1 < r)
    (A : Finset (Site d)) : (⨆ t, voterExtinctionWithin r t A) = r⁻¹ ^ A.card := by
  simp only [voterExtinctionWithin_eq_size hd (by linarith : 0 < r)]
  exact voter_size_extinction hr A.card

/-- The biased voter process started from a single mutant at any lattice site `x` survives with
probability `β/(1+β)`.

* The integer lattice has positive dimension `d`.
* The selective advantage `β` is strictly positive, so mutant fitness is `1+β`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §2.4, (2.3).
-/
theorem voter_survival_singleton {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (x : Site d) :
    1 - (⨆ t, voterExtinctionWithin (1 + β) t {x}) = β / (1 + β) := by
  rw [voter_lattice_extinction hd (by linarith : 1 < 1 + β), card_singleton, pow_one]
  have h : 1 + β ≠ 0 := by positivity
  apply (eq_div_iff h).2
  rw [sub_mul, one_mul, inv_mul_cancel₀ h]
  ring

end Domains.Biology.PopulationDynamics.SpatialMoran
