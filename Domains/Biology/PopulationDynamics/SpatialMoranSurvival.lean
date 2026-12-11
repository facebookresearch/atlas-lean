/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.HalfLineAbsorption
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Group.Pi.Lemmas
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

/-- The nearest-neighbor displacements on the integer lattice of dimension `d` are the positive
and negative coordinate unit vectors. In dimension zero this set is empty.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §3.
-/
def latticeDirections (d : ℕ) : Finset (Fin d → ℤ) :=
  univ.biUnion fun i => {Pi.single i (1 : ℤ), -Pi.single i (1 : ℤ)}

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

private noncomputable def edgeScore (r : ℝ) (D A : Finset V) (f : Finset V → ℝ)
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
    jumpScore r lineDirections (mutantInterval a (k+1)) f =
      r / (1+r) * (f (mutantInterval (a-1) (k+2)) + f (mutantInterval a (k+2))) +
      1 / (if k = 0 then 2 else 1+r) *
        (f (mutantInterval (a+1) k) + f (mutantInterval a k)) := by
  let A := mutantInterval a (k+1)
  let b := a + (k : ℤ)
  have mem (x : ℤ) : x ∈ A ↔ a ≤ x ∧ x ≤ b := by
    simp only [A, b, mutantInterval, mem_Ico, Nat.cast_add, Nat.cast_one]; omega
  have ha := (mem a).2 (by dsimp [b]; omega)
  have hb := (mem b).2 (by dsimp [b]; omega)
  have hL : insert (a-1) A = mutantInterval (a-1) (k+2) := by
    ext z; simp only [mem_insert, mem, mutantInterval, mem_Ico, Nat.cast_add, Nat.cast_ofNat];
    dsimp [b]; omega
  have hR : insert (b+1) A = mutantInterval a (k+2) := by
    ext z; simp only [mem_insert, mem, mutantInterval, mem_Ico, Nat.cast_add, Nat.cast_ofNat];
    dsimp [b]; omega
  have hEl : A.erase a = mutantInterval (a+1) k := by
    ext z; simp only [mem_erase, mem, mutantInterval, mem_Ico]; dsimp [b]; omega
  have hEr : A.erase b = mutantInterval a k := by
    ext z; simp only [mem_erase, mem, mutantInterval, mem_Ico]; dsimp [b]; omega
  have wl : neighborWeight r lineDirections A (a-1) = 1+r := by
    rw [line_weight]; simp only [mem]; dsimp [b]; split_ifs <;> first | omega | rfl
  have wr : neighborWeight r lineDirections A (b+1) = 1+r := by
    rw [line_weight]; simp only [mem]; dsimp [b]; split_ifs <;> first | omega | ring
  have wa : neighborWeight r lineDirections A a = if k = 0 then 2 else 1+r := by
    rw [line_weight]; simp only [mem]; dsimp [b]; split_ifs <;> first | omega | ring
  have wb : neighborWeight r lineDirections A b = if k = 0 then 2 else 1+r := by
    rw [line_weight]; simp only [mem]; dsimp [b]; split_ifs <;> first | omega | ring
  let L := r / (1+r) * f (mutantInterval (a-1) (k+2)) +
    1 / (if k = 0 then 2 else 1+r) * f (mutantInterval (a+1) k)
  let R := r / (1+r) * f (mutantInterval a (k+2)) +
    1 / (if k = 0 then 2 else 1+r) * f (mutantInterval a k)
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
  simp only [sum_ite_eq', ha, hb, if_true]
  dsimp [L, R]; ring

/-- The interval-size chain's up probability at size `k+1` is `2r/(1+3r)` if `k=0`, and
`r/(1+r)` otherwise. The biological regime is positive mutant fitness `r`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.3.
-/
noncomputable def intervalUp (r : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2*r/(1+3*r) else r/(1+r)

/-- For positive fitness `r`, starting from any interval of `n` sites beginning at `a`, the
probability of extinction by jump `t` is that of the half-line walk with up weights `intervalUp`.
This includes the empty initial interval. In particular, its reduction does not assume that the
size of an arbitrary higher-dimensional configuration is a Markov chain.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.3; finite horizons derived here.
-/
theorem extinctionWithin_interval {r : ℝ} (hr : 0 < r) (t n : ℕ) (a : ℤ) :
    extinctionWithin r lineDirections t (mutantInterval a n) = hitZeroWithin (intervalUp r) t n := by
  induction t generalizing n a with
  | zero => cases n <;> simp [extinctionWithin, hitZeroWithin, interval_empty, interval_ne]
  | succ t ih =>
    cases n with
    | zero => simp [extinctionWithin, hitZeroWithin, interval_empty]
    | succ k =>
      rw [extinctionWithin, if_neg (interval_ne a k), interval_score, interval_score]
      simp only [ih, hitZeroWithin, intervalUp]
      have h1 : 0 < 1+r := by linarith
      have h3 : 0 < 1+3*r := by linarith
      split_ifs with hk
      · have h : 0 < r/(1+r)*(1+1) + 1/(2:ℝ)*(1+1) := by positivity
        field_simp <;> ring
      · have h : 0 < r/(1+r)*(1+1) + 1/(1+r)*(1+1) := by positivity
        field_simp <;> ring

private noncomputable def profile (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (r+1)/(3*r-1) * r⁻¹^k

private theorem profile_harmonic {r : ℝ} (hr : 1 < r) (k : ℕ) :
    profile r (k+1) = intervalUp r k * profile r (k+2) + (1-intervalUp r k) * profile r k := by
  have hr0 : 0 < r := by linarith
  have h1 : 0 < 1+r := by linarith
  have h2 : 0 < 3*r-1 := by linarith
  have h3 : 0 < 1+3*r := by linarith
  cases k with
  | zero => simp [profile, intervalUp]; field_simp <;> ring
  | succ k => simp only [profile, intervalUp, Nat.succ_ne_zero, if_false, pow_succ];
              field_simp <;> ring

private theorem extinction_limit {r : ℝ} (hr : 1 < r) (n : ℕ) (a : ℤ) :
    Tendsto (fun t => extinctionWithin r lineDirections t (mutantInterval a n)) atTop
      (𝓝 (profile r n)) ∧
      (⨆ t, extinctionWithin r lineDirections t (mutantInterval a n)) = profile r n := by
  simp only [extinctionWithin_interval (by linarith : 0 < r)]
  apply tendsto_hitZeroWithin_of_harmonic _ _ rfl _ (profile_harmonic hr)
  · intro k; unfold intervalUp; split <;> constructor <;> first | positivity | apply (div_le_one _).2 <;> linarith
  · intro k; cases k with
    | zero => norm_num [profile]
    | succ k => have : 0 < 3*r-1 := by linarith
                have : 0 < r := by linarith
                dsimp [profile]; positivity
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r⁻¹)
      (inv_lt_one_of_one_lt₀ hr)).const_mul ((r+1)/(3*r-1))
    simpa only [mul_zero, Function.comp_def, profile] using h

/-- For advantageous mutant fitness `r > 1`, starting with the `k+1` consecutive integer sites
beginning at `a`, eventual extinction has probability `(r+1)/(3r-1) · (1/r)^k`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.4, equation (4.3).
-/
theorem extinction_interval {r : ℝ} (hr : 1 < r) (a : ℤ) (k : ℕ) :
    (⨆ t, extinctionWithin r lineDirections t (mutantInterval a (k+1))) =
      (r+1)/(3*r-1) * r⁻¹^k := by
  exact (extinction_limit hr (k+1) a).2

/-- From a singleton at any integer site `a`, the probability of survival for advantageous
fitness `r > 1` is `2(r-1)/(3r-1)`.

Sources: Foo, Gunnarsson, Leder and Sivakoff, arXiv:2209.11852v1, §4.3, equation (4.2).
-/
theorem survival_singleton {r : ℝ} (hr : 1 < r) (a : ℤ) :
    survival r lineDirections {a} = 2*(r-1)/(3*r-1) := by
  have h : mutantInterval a 1 = {a} := by
    ext z; simp only [mutantInterval, mem_Ico, Nat.cast_one, mem_singleton]; omega
  rw [survival, ← h, extinction_interval hr a 0, pow_zero, mul_one]
  have : 0 < 3*r-1 := by linarith
  field_simp <;> ring

end Domains.Biology.PopulationDynamics.SpatialMoran
