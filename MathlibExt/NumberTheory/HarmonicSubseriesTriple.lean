/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Harmonic subseries triples have nonempty interior

The first and second differences of the three shifted reciprocal sums have different
orders of magnitude. At scale `N`, multiply these coordinates by `N`, `N²`, and `N³`.
Three blocks near `N`, `2N`, and `3N` then give three independent limiting directions.
Selecting a rounded number of terms from each block approximates a centered target;
the residual lies in the smaller box at the next scale. The blocks are disjoint and
one extra denominator per scale forces the resulting set to be infinite. Geometric
summability and the vanishing residual give the exact represented point.

The result is Theorem 1 of Vjekoslav Kovač, *On the Set of Points Represented by
Harmonic Subseries*, https://arxiv.org/abs/2405.07681. The proof here uses a
three-coordinate block construction with consecutive denominators.
-/

namespace MathlibExt.NumberTheory.HarmonicSubseriesTripleInteriorErdosProblem268Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #268, https://www.erdosproblems.com/268 (status PROVED
(LEAN)); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
(1980), p. 65. UnsolvedMath record UM-30006799 (`EP-268`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

"Contains an open set" means a nonempty one (the empty set is open), i.e. `X` has nonempty interior
in `ℝ × ℝ × ℝ` (product topology, the Euclidean one). `A` is a set of positive integers.
formal-conjectures `ErdosProblems/268.lean` states every dimension `d` and allows `0 ∈ A` (which
only adds points); this module states the problem as posed (no code imported).
-/

@[expose] public section

/-- The point `(∑_{n ∈ A} 1/n, ∑_{n ∈ A} 1/(n + 1), ∑_{n ∈ A} 1/(n + 2))` of `ℝ³`. -/
noncomputable def harmonicTriple (A : Set ℕ) : ℝ × ℝ × ℝ :=
  (∑' n : A, (1 : ℝ) / (n : ℕ), ∑' n : A, (1 : ℝ) / ((n : ℕ) + 1),
    ∑' n : A, (1 : ℝ) / ((n : ℕ) + 2))

/-- Erdős Problem 268: the set of points `harmonicTriple A`, as `A` ranges over the infinite sets
of positive integers with `∑_{n ∈ A} 1/n < ∞`, contains a nonempty open set. -/
def harmonicTriplesHaveInterior : Prop :=
  (interior {x : ℝ × ℝ × ℝ | ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧
    Summable (fun n : A => (1 : ℝ) / (n : ℕ)) ∧ x = harmonicTriple A}).Nonempty

end

-- Inverse of the matrix with the three limiting atom vectors as columns.
private noncomputable def coefficient (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(v 0 - 5 * v 1 + 3 * v 2) / 2,
    -8 * v 0 + 32 * v 1 - 12 * v 2,
    (27 * v 0 - 81 * v 1 + 27 * v 2) / 2]

private noncomputable def basis (a i : Fin 3) : ℝ :=
  ![![1, 1, 2], ![1 / 2, 1 / 4, 1 / 4], ![1 / 3, 1 / 9, 2 / 27]] a i

private theorem basis_coefficient (v : Fin 3 → ℝ) (i : Fin 3) :
    (∑ a : Fin 3, coefficient v a * basis a i) = v i := by
  fin_cases i <;> simp [Fin.sum_univ_three, coefficient, basis] <;> ring

private theorem coefficient_bounds (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ 640)
    (a : Fin 3) : |coefficient v a| ≤ 43200 := by
  have h0 := abs_le.mp (hv 0)
  have h1 := abs_le.mp (hv 1)
  have h2 := abs_le.mp (hv 2)
  apply abs_le.mpr
  fin_cases a <;> simp [coefficient] <;> constructor <;> linarith

private theorem round_count (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 100000) :
    ∃ j : ℕ, j ≤ 100000 ∧ |(j : ℝ) - x| ≤ 1 := by
  have hf : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr h0
  let j := (⌊x⌋).toNat
  have hj : (j : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg hf
  have hc : (j : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast hj
  have hle : (j : ℝ) ≤ 100000 := hc ▸ (Int.floor_le x).trans h1
  refine ⟨j, by exact_mod_cast hle, ?_⟩
  rw [abs_le, hc]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

private theorem exists_counts (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ 640) :
    ∃ c : Fin 3 → ℕ, (∀ a, c a ≤ 100000) ∧
      ∀ i, |(∑ a : Fin 3, ((c a : ℝ) - 50000) * basis a i) - v i| ≤ 6 := by
  have h : ∀ a, ∃ j : ℕ, j ≤ 100000 ∧ |(j : ℝ) - (50000 + coefficient v a)| ≤ 1 := by
    intro a
    have hb := abs_le.mp (coefficient_bounds v hv a)
    exact round_count _ (by linarith [hb.1]) (by linarith [hb.2])
  choose c hc hround using h
  refine ⟨c, hc, fun i => ?_⟩
  have hb (a : Fin 3) : |basis a i| ≤ 2 := by
    fin_cases a <;> fin_cases i <;> norm_num [basis]
  rw [← basis_coefficient v i, ← Finset.sum_sub_distrib]
  calc
    |∑ a : Fin 3, (((c a : ℝ) - 50000) * basis a i - coefficient v a * basis a i)|
        ≤ ∑ a : Fin 3, |((c a : ℝ) - 50000) * basis a i - coefficient v a * basis a i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, (2 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← sub_mul, abs_mul]
      have hr : |(c a : ℝ) - 50000 - coefficient v a| ≤ 1 := by
        simpa only [sub_sub] using hround a
      exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans
        (by simpa only [one_mul] using hb a)
    _ = 6 := by norm_num

-- Perturbing one reciprocal factor controls the products in all three coordinates.
private theorem reciprocal_error (a x : ℝ) (ha : 1 ≤ a) (hx : 0 ≤ x) :
    |1 / (a + x) - 1 / a| ≤ x := by
  have ha0 : 0 < a := by linarith
  have hax : 0 < a + x := by linarith
  have hf : 1 / (a + x) - 1 / a = -(x / (a * (a + x))) := by
    field_simp [ne_of_gt ha0, ne_of_gt hax]
    ring
  rw [hf, abs_neg, abs_of_nonneg (div_nonneg hx (mul_pos ha0 hax).le)]
  apply (div_le_iff₀ (mul_pos ha0 hax)).2
  have hd : 1 ≤ a * (a + x) := by
    have hax1 : 1 ≤ a + x := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hax1)]
  calc x = x * 1 := (mul_one x).symm
    _ ≤ x * (a * (a + x)) := mul_le_mul_of_nonneg_left hd hx

private theorem product_error (a b c d : ℝ) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * b - c * d| ≤ |a - c| + |b - d| := by
  have he : a * b - c * d = (a - c) * b + c * (b - d) := by ring
  rw [he]
  calc
    |(a - c) * b + c * (b - d)| ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le ..
    _ ≤ |a - c| + |b - d| := by
      rw [abs_mul, abs_mul]
      apply add_le_add
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (abs_nonneg (a - c))
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (abs_nonneg (b - d))

private noncomputable def moments (a b c : ℝ) : Fin 3 → ℝ :=
  ![a, a * b, 2 * (a * b * c)]

private theorem moments_error {a b c w η : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hw : |w| ≤ 1) (ha0 : |a - w| ≤ η) (hb0 : |b - w| ≤ η)
    (hc0 : |c - w| ≤ η) (i : Fin 3) :
    |moments a b c i - moments w w w i| ≤ 6 * η := by
  have hη := (abs_nonneg (a - w)).trans ha0
  have hh : |a * b - w * w| ≤ 2 * η := by
    have z := product_error a b w w hb hw
    linarith [add_le_add ha0 hb0]
  have hww : |w * w| ≤ 1 := by
    rw [abs_mul]
    calc
      |w| * |w| ≤ 1 * |w| := mul_le_mul_of_nonneg_right hw (abs_nonneg w)
      _ = |w| := one_mul _
      _ ≤ 1 := hw
  have hhh : |a * b * c - w * w * w| ≤ 3 * η := by
    have z := product_error (a * b) c (w * w) w hc hww
    linarith [add_le_add hh hc0]
  fin_cases i
  · simp [moments]
    linarith
  · simp [moments]
    linarith
  · change |2 * (a * b * c) - 2 * (w * w * w)| ≤ 6 * η
    rw [← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith

private noncomputable def scaledAtom (N a : ℝ) (j : ℕ) : Fin 3 → ℝ :=
  moments (1 / (a + j / N)) (1 / (a + (j + 1 : ℕ) / N))
    (1 / (a + (j + 2 : ℕ) / N))

private theorem scaledAtom_error (N a K : ℝ) (hN : 0 < N) (hA : 1 ≤ a)
    (j : ℕ) (hj : (j : ℝ) ≤ K) (i : Fin 3) :
    |scaledAtom N a j i - moments (1 / a) (1 / a) (1 / a) i| ≤ 6 * ((K + 2) / N) := by
  have unit (x : ℝ) (hx : 0 ≤ x) : |1 / (a + x)| ≤ 1 := by
    have h : 0 < a + x := by linarith
    rw [abs_of_nonneg (div_nonneg zero_le_one h.le)]
    apply (div_le_iff₀ h).2
    linarith
  have dev (r : ℕ) (hr : r ≤ 2) :
      |1 / (a + ((j + r : ℕ) : ℝ) / N) - 1 / a| ≤ (K + 2) / N := by
    refine (reciprocal_error a _ hA (by positivity)).trans ?_
    apply div_le_div_of_nonneg_right _ hN.le
    push_cast
    have hz : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    linarith
  unfold scaledAtom
  apply moments_error (unit _ (by positivity)) (unit _ (by positivity))
    (by simpa only [add_zero] using unit 0 le_rfl)
  · simpa only [Nat.add_zero] using dev 0 (by decide)
  · exact dev 1 (by decide)
  · exact dev 2 (by decide)


private noncomputable def atom (n : ℕ) : Fin 3 → ℝ :=
  moments (1 / (n : ℝ)) (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 2))

private theorem atom_first_difference (n : ℕ) (hn : 0 < n) :
    atom n 1 = 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  simp [atom, moments]
  field_simp [ne_of_gt hn0, ne_of_gt hn1]
  ring

private theorem atom_second_difference (n : ℕ) (hn : 0 < n) :
    atom n 2 = 1 / (n : ℝ) - 2 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 2) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hn2 : 0 < (n : ℝ) + 2 := by positivity
  simp [atom, moments]
  field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
  ring

private theorem factor_rescale (N a j r : ℕ) (hN : 0 < N) (ha : 0 < a) :
    1 / ((a : ℝ) + ((j + r : ℕ) : ℝ) / (N : ℝ)) =
      (N : ℝ) * (1 / (((a * N + j + r : ℕ) : ℝ))) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  push_cast
  have hs : 0 < (a : ℝ) + ((j : ℝ) + r) / N := by positivity
  have ht : 0 < (a : ℝ) * N + j + r := by positivity
  field_simp [ne_of_gt hN0, ne_of_gt hs, ne_of_gt ht]
  ring

private theorem atom_rescale (N a j : ℕ) (hN : 0 < N) (ha : 0 < a) (i : Fin 3) :
    (N : ℝ) ^ (i.val + 1) * atom (a * N + j) i = scaledAtom N a j i := by
  have f0 := factor_rescale N a j 0 hN ha
  have f1 := factor_rescale N a j 1 hN ha
  have f2 := factor_rescale N a j 2 hN ha
  simp only [Nat.add_zero] at f0
  push_cast at f1 f2
  fin_cases i <;> simp [atom, scaledAtom, moments, f0, f1, f2] <;> ring

private def blockLength : ℕ := 100000

private def blockIndex (N : ℕ) (a : Fin 3) (j : ℕ) : ℕ := (a.val + 1) * N + j

private noncomputable def blockMass (N : ℕ) (c : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  ∑ a : Fin 3, ∑ j ∈ Finset.range (c a), atom (blockIndex N a j) i

private noncomputable def idealMass (c : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  ∑ a : Fin 3, (c a : ℝ) * basis a i

private theorem ideal_basis (a i : Fin 3) :
    moments (1 / ((a.val + 1 : ℕ) : ℝ)) (1 / ((a.val + 1 : ℕ) : ℝ))
      (1 / ((a.val + 1 : ℕ) : ℝ)) i = basis a i := by
  fin_cases a <;> fin_cases i <;> norm_num [moments, basis]

private theorem selected_atom_error (N : ℕ) (hN : 120002400000 ≤ N) (a i : Fin 3)
    (j : ℕ) (hj : j < blockLength) :
    |(N : ℝ) ^ (i.val + 1) * atom (blockIndex N a j) i - basis a i| ≤ 1 / 200000 := by
  have hpos : 0 < N := by omega
  have hn : (120002400000 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by positivity
  have ha0 : (1 : ℝ) ≤ ((a.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le a.val)
  have hj0 : (j : ℝ) ≤ 100000 := by
    change j < 100000 at hj
    exact_mod_cast hj.le
  rw [blockIndex, atom_rescale N (a.val + 1) j hpos (by omega), ← ideal_basis]
  refine (scaledAtom_error N ((a.val + 1 : ℕ) : ℝ) 100000 hn0 ha0 j hj0 i).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hn0]
  linarith

-- Each of the three selected blocks has at most `blockLength` terms.
private theorem blockMass_error (N : ℕ) (hN : 120002400000 ≤ N) (c : Fin 3 → ℕ)
    (hc : ∀ a, c a ≤ blockLength) (i : Fin 3) :
    |(N : ℝ) ^ (i.val + 1) * blockMass N c i - idealMass c i| ≤ 3 / 2 := by
  have hp (a : Fin 3) :
      |(N : ℝ) ^ (i.val + 1) * (∑ j ∈ Finset.range (c a), atom (blockIndex N a j) i) -
        (c a : ℝ) * basis a i| ≤ 1 / 2 := by
    have hc0 : (c a : ℝ) ≤ 100000 := by exact_mod_cast hc a
    have hconst : (∑ _ ∈ Finset.range (c a), basis a i) = (c a : ℝ) * basis a i := by
      simp [nsmul_eq_mul]
    simp only [Finset.mul_sum]
    rw [← hconst, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ j ∈ Finset.range (c a),
        |(N : ℝ) ^ (i.val + 1) * atom (blockIndex N a j) i - basis a i|) ≤
          ∑ _ ∈ Finset.range (c a), (1 / 200000 : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact selected_atom_error N hN a i j ((Finset.mem_range.mp hj).trans_le (hc a))
      _ = (c a : ℝ) * (1 / 200000) := by simp [nsmul_eq_mul]
      _ ≤ 1 / 2 := by linarith
  simp only [blockMass, idealMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ a : Fin 3, |(∑ j ∈ Finset.range (c a),
        (N : ℝ) ^ (i.val + 1) * atom (blockIndex N a j) i) - (c a : ℝ) * basis a i|) ≤
        ∑ _ : Fin 3, (1 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [Finset.mul_sum] using hp a
    _ = 3 / 2 := by norm_num

private noncomputable def centeredMass (N : ℕ) (c : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  blockMass N c i - blockMass N (fun _ => blockLength) i / 2

private theorem next_residual (N : ℕ) (hN : 120002400000 ≤ N) (u : Fin 3 → ℝ)
    (hu : ∀ i, |(N : ℝ) ^ (i.val + 1) * u i| ≤ 640) :
    ∃ c : Fin 3 → ℕ, (∀ a, c a ≤ blockLength) ∧
      ∀ i, |((4 * N : ℕ) : ℝ) ^ (i.val + 1) * (u i - centeredMass N c i)| ≤ 640 := by
  let v : Fin 3 → ℝ := fun i => (N : ℝ) ^ (i.val + 1) * u i
  obtain ⟨c, hc, hr⟩ := exists_counts v hu
  have hc' : ∀ a, c a ≤ blockLength := hc
  refine ⟨c, hc', fun i => ?_⟩
  have hfull := blockMass_error N hN (fun _ => blockLength) (fun _ => le_rfl) i
  have hsel := blockMass_error N hN c hc' i
  have hideal : (∑ a : Fin 3, ((c a : ℝ) - 50000) * basis a i) =
      idealMass c i - idealMass (fun _ => blockLength) i / 2 := by
    simp only [idealMass, sub_mul, Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    change (50000 : ℝ) * basis a i = ((100000 : ℕ) : ℝ) * basis a i * (2 : ℝ)⁻¹
    ring
  have hcAbs := abs_le.mp (hr i)
  rw [hideal] at hcAbs
  have hnorm : |(N : ℝ) ^ (i.val + 1) * (u i - centeredMass N c i)| ≤ 10 := by
    rw [abs_le]
    have h0 := abs_le.mp hfull
    have h1 := abs_le.mp hsel
    unfold centeredMass
    simp only [mul_sub]
    dsimp only [v] at hcAbs
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, hcAbs.1, hcAbs.2]
  push_cast
  rw [mul_pow, mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ (i.val + 1))]
  have hp : (4 : ℝ) ^ (i.val + 1) ≤ 64 := by
    fin_cases i <;> norm_num
  calc
    (4 : ℝ) ^ (i.val + 1) * |(N : ℝ) ^ (i.val + 1) * (u i - centeredMass N c i)| ≤
        (4 : ℝ) ^ (i.val + 1) * 10 := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ 640 := by linarith

private def initialScale : ℕ := 120002400000
private def stageScale (n : ℕ) : ℕ := initialScale * 4 ^ n

private theorem stageScale_succ (n : ℕ) : stageScale (n + 1) = 4 * stageScale n := by
  simp only [stageScale, pow_succ]
  ring

private theorem initialScale_le (n : ℕ) : initialScale ≤ stageScale n := by
  have h : 1 ≤ 4 ^ n := Nat.one_le_pow n _ (by decide)
  simpa only [stageScale, Nat.mul_one] using Nat.mul_le_mul_left initialScale h

private theorem blockLength_lt_scale (n : ℕ) : blockLength < stageScale n :=
  (show blockLength < initialScale by decide).trans_le (initialScale_le n)

-- The residual is constrained in the normalized box at its current scale.
private abbrev StageCounts := {c : Fin 3 → ℕ // ∀ a, c a ≤ blockLength}

private abbrev Residual (n : ℕ) := {u : Fin 3 → ℝ //
  ∀ i, |(stageScale n : ℝ) ^ (i.val + 1) * u i| ≤ 640}

private theorem choices_exist (n : ℕ) (u : Residual n) :
    ∃ c : StageCounts, ∀ i,
      |(stageScale (n + 1) : ℝ) ^ (i.val + 1) * (u.val i - centeredMass (stageScale n) c.val i)|
        ≤ 640 := by
  obtain ⟨c, hc, h⟩ := next_residual (stageScale n) (initialScale_le n) u.val u.property
  use ⟨c, hc⟩
  simpa only [stageScale_succ] using h

private noncomputable def chooseCounts (n : ℕ) (u : Residual n) : StageCounts :=
  (choices_exist n u).choose

private noncomputable def residualNext (n : ℕ) (u : Residual n) : Residual (n + 1) :=
  ⟨fun i => u.val i - centeredMass (stageScale n) (chooseCounts n u).val i,
    (choices_exist n u).choose_spec⟩

private noncomputable def residual (u : Residual 0) : (n : ℕ) → Residual n
  | 0 => u
  | n + 1 => residualNext n (residual u n)

private noncomputable def counts (u : Residual 0) (n : ℕ) : StageCounts :=
  chooseCounts n (residual u n)

private theorem residual_succ (u : Residual 0) (n : ℕ) (i : Fin 3) :
    (residual u (n + 1)).val i = (residual u n).val i -
      centeredMass (stageScale n) (counts u n).val i := rfl

private theorem sum_centeredMass_range (u : Residual 0) (i : Fin 3) (n : ℕ) :
    (∑ j ∈ Finset.range n, centeredMass (stageScale j) (counts u j).val i) =
      u.val i - (residual u n).val i := by
  induction n with
  | zero => simp [residual]
  | succ n ih => rw [Finset.sum_range_succ, ih, residual_succ]; ring

private theorem scale_mono : StrictMono stageScale := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h : 0 < stageScale j := (show 0 < initialScale by decide).trans_le (initialScale_le j)
  rw [stageScale_succ]
  omega

private def reserveIndex (n : ℕ) : ℕ := 3 * stageScale n + blockLength

private theorem blockIndex_bounds (n : ℕ) (a : Fin 3) (j : ℕ) (hj : j < blockLength) :
    stageScale n ≤ blockIndex (stageScale n) a j ∧
      blockIndex (stageScale n) a j < reserveIndex n := by
  have hl := blockLength_lt_scale n
  fin_cases a <;> simp [blockIndex, reserveIndex] <;> omega

private theorem reserveIndex_bounds (n : ℕ) :
    stageScale n ≤ reserveIndex n ∧ reserveIndex n < stageScale (n + 1) := by
  rw [stageScale_succ]
  have h := blockLength_lt_scale n
  unfold reserveIndex
  omega

-- Reserve one additional denominator at every stage to ensure infinitude.
private abbrev StageSlot (u : Residual 0) (n : ℕ) :=
  (Σ a : Fin 3, Fin ((counts u n).val a)) ⊕ Unit

private abbrev Slots (u : Residual 0) := Σ n : ℕ, StageSlot u n

private def slotIndex (u : Residual 0) : Slots u → ℕ
  | ⟨n, Sum.inl ⟨a, j⟩⟩ => blockIndex (stageScale n) a j.val
  | ⟨n, Sum.inr _⟩ => reserveIndex n

private theorem slotIndex_bounds (u : Residual 0) (s : Slots u) :
    stageScale s.1 ≤ slotIndex u s ∧ slotIndex u s < stageScale (s.1 + 1) := by
  rcases s with ⟨n, ⟨a, j⟩ | k⟩
  · have h := blockIndex_bounds n a j.val (j.isLt.trans_le ((counts u n).property a))
    exact ⟨h.1, h.2.trans (reserveIndex_bounds n).2⟩
  · exact reserveIndex_bounds n

private theorem sameStageSlot_injective (u : Residual 0) (n : ℕ) :
    Function.Injective (fun s : StageSlot u n => slotIndex u ⟨n, s⟩) := by
  rintro (⟨a, j⟩ | ⟨⟩) (⟨b, k⟩ | ⟨⟩) h
  · have hj : j.val < stageScale n :=
      (j.isLt.trans_le ((counts u n).property a)).trans (blockLength_lt_scale n)
    have hk : k.val < stageScale n :=
      (k.isLt.trans_le ((counts u n).property b)).trans (blockLength_lt_scale n)
    change (a.val + 1) * stageScale n + j.val = (b.val + 1) * stageScale n + k.val at h
    have hab : a = b := by
      apply Fin.ext
      have norm (r s : ℕ) (hs : s < stageScale n) :
          (r * stageScale n + s) / stageScale n = r := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < stageScale n),
          Nat.div_eq_of_lt hs, Nat.add_zero]
      have he := congrArg (fun t => t / stageScale n) h
      rw [norm _ _ hj, norm _ _ hk] at he
      omega
    subst b
    have h' : j = k := Fin.ext (Nat.add_left_cancel h)
    subst k
    rfl
  · have h0 := blockIndex_bounds n a j.val (j.isLt.trans_le ((counts u n).property a))
    exact (h0.2.ne h).elim
  · have h0 := blockIndex_bounds n b k.val (k.isLt.trans_le ((counts u n).property b))
    exact (h0.2.ne h.symm).elim
  · rfl

private theorem slotIndex_injective (u : Residual 0) : Function.Injective (slotIndex u) := by
  rintro ⟨n, s⟩ ⟨m, t⟩ h
  have hn := slotIndex_bounds u ⟨n, s⟩
  have hm := slotIndex_bounds u ⟨m, t⟩
  change stageScale n ≤ slotIndex u ⟨n, s⟩ ∧
    slotIndex u ⟨n, s⟩ < stageScale (n + 1) at hn
  change stageScale m ≤ slotIndex u ⟨m, t⟩ ∧
    slotIndex u ⟨m, t⟩ < stageScale (m + 1) at hm
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | heq | hlt
    · have hm' := scale_mono.monotone (Nat.succ_le_of_lt hlt)
      change stageScale (n + 1) ≤ stageScale m at hm'
      omega
    · exact heq
    · have hn' := scale_mono.monotone (Nat.succ_le_of_lt hlt)
      change stageScale (m + 1) ≤ stageScale n at hn'
      omega
  subst m
  congr 1
  exact sameStageSlot_injective u n h

open Filter
open scoped Topology

private theorem scale_pos (n : ℕ) : 0 < stageScale n :=
  (show 0 < initialScale by decide).trans_le (initialScale_le n)

private theorem reciprocal_scale_eq (q : ℝ) (n : ℕ) :
    q / (stageScale n : ℝ) = (q / (initialScale : ℝ)) * (1 / 4 : ℝ) ^ n := by
  rw [stageScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, div_mul_eq_div_div]
  ring

private theorem summable_reciprocal_scale (q : ℝ) :
    Summable (fun n : ℕ => q / (stageScale n : ℝ)) := by
  simpa only [reciprocal_scale_eq] using
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (q / (initialScale : ℝ))

private theorem residual_tendsto (u : Residual 0) (i : Fin 3) :
    Tendsto (fun n => (residual u n).val i) atTop (𝓝 0) := by
  have hb (n : ℕ) : |(residual u n).val i| ≤ 640 / (stageScale n : ℝ) := by
    have hreal : 0 < (stageScale n : ℝ) := by exact_mod_cast scale_pos n
    have hone : 1 ≤ (stageScale n : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (scale_pos n))
    have hp := le_self_pow₀ hone (show i.val + 1 ≠ 0 by omega)
    apply (le_div_iff₀ hreal).2
    have hi := (residual u n).property i
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (stageScale n : ℝ) ^ (i.val + 1))] at hi
    calc
      |(residual u n).val i| * (stageScale n : ℝ) =
          (stageScale n : ℝ) * |(residual u n).val i| := mul_comm _ _
      _ ≤ (stageScale n : ℝ) ^ (i.val + 1) * |(residual u n).val i| :=
        mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      _ ≤ 640 := hi
  have hz : Tendsto (fun n : ℕ => (640 : ℝ) / (stageScale n : ℝ)) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)
    simpa only [reciprocal_scale_eq, mul_zero] using hp.const_mul
      ((640 : ℝ) / (initialScale : ℝ))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => abs_nonneg _) hb

private noncomputable def reciprocal (r n : ℕ) : ℝ := 1 / ((n : ℝ) + r)

private theorem reciprocal_nonneg (r n : ℕ) : 0 ≤ reciprocal r n := by
  unfold reciprocal
  positivity

private theorem reciprocal_le (r s n : ℕ) (hs : 0 < s) (hn : s ≤ n) :
    reciprocal r n ≤ 1 / (s : ℝ) := by
  unfold reciprocal
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
  have hs1 : (s : ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left zero_le_one hs0
    (hs1.trans (le_add_of_nonneg_right (by positivity)))

private theorem atom_nonneg (n : ℕ) (i : Fin 3) : 0 ≤ atom n i := by
  fin_cases i
  · change 0 ≤ 1 / (n : ℝ)
    positivity
  · change 0 ≤ (1 / (n : ℝ)) * (1 / ((n : ℝ) + 1))
    positivity
  · change 0 ≤ 2 * ((1 / (n : ℝ)) * (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 2)))
    positivity

private theorem atom_le (i : Fin 3) (s n : ℕ) (hs : 0 < s) (hn : s ≤ n) :
    atom n i ≤ 2 / (s : ℝ) := by
  have hn' : 1 ≤ n := hs.trans_le hn
  have h0 := reciprocal_le 0 s n hs hn
  have h1 := reciprocal_le 1 1 n (by decide) hn'
  have h2 := reciprocal_le 2 1 n (by decide) hn'
  have h₁ : 1 / ((n : ℝ) + 1) ≤ 1 := by simpa [reciprocal] using h1
  have h₂ : 1 / ((n : ℝ) + 2) ≤ 1 := by simpa [reciprocal] using h2
  have ha : 1 / (n : ℝ) ≤ 1 / (s : ℝ) := by simpa [reciprocal] using h0
  have h12 : (1 / (n : ℝ)) * (1 / ((n : ℝ) + 1)) ≤ 1 / (s : ℝ) := by
    calc
      (1 / (n : ℝ)) * (1 / ((n : ℝ) + 1)) ≤ (1 / (n : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ 1 / (s : ℝ) := by simpa using ha
  have h123 : (1 / (n : ℝ)) * (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 2)) ≤
      1 / (s : ℝ) := by
    calc
      _ ≤ (1 / (n : ℝ)) * (1 / ((n : ℝ) + 1)) * 1 :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ _ := by simpa using h12
  have hb : 1 / (s : ℝ) ≤ 2 / (s : ℝ) := by
    rw [show (2 : ℝ) / s = 2 * (1 / s) by ring]
    linarith [show (0 : ℝ) ≤ 1 / s by positivity]
  fin_cases i
  · exact ha.trans hb
  · exact h12.trans hb
  · change 2 * (1 / (n : ℝ) * (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 2))) ≤ 2 / (s : ℝ)
    rw [show (2 : ℝ) / s = 2 * (1 / s) by ring]
    exact mul_le_mul_of_nonneg_left h123 (by norm_num)

private noncomputable def blockSum (f : ℕ → ℝ) (n : ℕ) (c : StageCounts) : ℝ :=
  ∑ a : Fin 3, ∑ j ∈ Finset.range (c.val a), f (blockIndex (stageScale n) a j)

private theorem blockSum_nonneg (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (c : StageCounts) :
    0 ≤ blockSum f n c :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hf _))

private theorem blockSum_le (f : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hf : ∀ (j n : ℕ), stageScale j ≤ n → f n ≤ q / (stageScale j : ℝ))
    (n : ℕ) (c : StageCounts) :
    blockSum f n c ≤ (3 * (blockLength : ℝ) * q) / (stageScale n : ℝ) := by
  have hs0 : 0 < (stageScale n : ℝ) := by exact_mod_cast scale_pos n
  calc
    blockSum f n c ≤ ∑ _ : Fin 3, (blockLength : ℝ) * (q / (stageScale n : ℝ)) := by
      unfold blockSum
      apply Finset.sum_le_sum
      intro a _
      calc
        (∑ j ∈ Finset.range (c.val a), f (blockIndex (stageScale n) a j)) ≤
            ∑ _ ∈ Finset.range (c.val a), q / (stageScale n : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := (Finset.mem_range.mp hj).trans_le (c.property a)
          exact hf n _ (blockIndex_bounds n a j hj').1
        _ = (c.val a : ℝ) * (q / (stageScale n : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ (blockLength : ℝ) * (q / (stageScale n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast c.property a) (div_nonneg hq hs0.le)
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem blockSum_summable (f : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ (j n : ℕ), stageScale j ≤ n → f n ≤ q / (stageScale j : ℝ))
    (c : ℕ → StageCounts) : Summable (fun n => blockSum f n (c n)) :=
  .of_nonneg_of_le (fun n => blockSum_nonneg f hf n (c n))
    (fun n => blockSum_le f q hq h n (c n)) (summable_reciprocal_scale (3 * (blockLength : ℝ) * q))

private theorem reserve_summable (f : ℕ → ℝ) (q : ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ (j n : ℕ), stageScale j ≤ n → f n ≤ q / (stageScale j : ℝ)) :
    Summable (fun n => f (reserveIndex n)) :=
  .of_nonneg_of_le (fun n => hf (reserveIndex n))
    (fun n => h n _ (reserveIndex_bounds n).1) (summable_reciprocal_scale q)

private theorem sum_slot_fiber (u : Residual 0) (f : ℕ → ℝ) (n : ℕ) :
    (∑ x : StageSlot u n, f (slotIndex u ⟨n, x⟩)) =
      blockSum f n (counts u n) + f (reserveIndex n) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [slotIndex, Fintype.sum_unique, blockSum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact Fin.sum_univ_eq_sum_range (fun j => f (blockIndex (stageScale n) a j)) _

private theorem slots_summable (u : Residual 0) (f : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hf : ∀ x, 0 ≤ f x) (h : ∀ (j n : ℕ), stageScale j ≤ n → f n ≤ q / (stageScale j : ℝ)) :
    Summable (fun x : Slots u => f (slotIndex u x)) := by
  refine (summable_sigma_of_nonneg (fun x : Slots u => hf (slotIndex u x))).2 ⟨?_, ?_⟩
  · intro n
    exact (hasSum_fintype (fun x : StageSlot u n => f (slotIndex u ⟨n, x⟩)) _).summable
  · simpa only [tsum_fintype, sum_slot_fiber] using
      (blockSum_summable f q hq hf h (counts u)).add (reserve_summable f q hf h)

private noncomputable def fullCounts : StageCounts := ⟨fun _ => blockLength, fun _ => le_rfl⟩

private theorem chosen_atoms_summable (u : Residual 0) (i : Fin 3) :
    Summable (fun s : Slots u => atom (slotIndex u s) i) :=
  slots_summable u (fun n => atom n i) 2 (by norm_num) (fun n => atom_nonneg n i)
    (fun j n h => atom_le i _ n (scale_pos j) h)

private theorem all_block_atoms_summable (i : Fin 3) :
    Summable (fun n => blockMass (stageScale n) fullCounts.val i) :=
  blockSum_summable (fun n => atom n i) 2 (by norm_num) (fun n => atom_nonneg n i)
    (fun j n h => atom_le i _ n (scale_pos j) h) (fun _ => fullCounts)

private theorem chosen_block_atoms_summable (u : Residual 0) (i : Fin 3) :
    Summable (fun n => blockMass (stageScale n) (counts u n).val i) :=
  blockSum_summable (fun n => atom n i) 2 (by norm_num) (fun n => atom_nonneg n i)
    (fun j n h => atom_le i _ n (scale_pos j) h) (counts u)

private theorem reserve_atoms_summable (i : Fin 3) :
    Summable (fun n => atom (reserveIndex n) i) :=
  reserve_summable (fun n => atom n i) 2 (fun n => atom_nonneg n i)
    (fun j n h => atom_le i _ n (scale_pos j) h)

private noncomputable def center (i : Fin 3) : ℝ :=
  ((∑' n, blockMass (stageScale n) fullCounts.val i) / 2) + ∑' n, atom (reserveIndex n) i

-- The finite partial sums telescope to the target minus the shrinking residual.
private theorem centered_hasSum (u : Residual 0) (i : Fin 3) :
    HasSum (fun n => centeredMass (stageScale n) (counts u n).val i) (u.val i) := by
  have hs := (chosen_block_atoms_summable u i).sub ((all_block_atoms_summable i).div_const 2)
  apply (Summable.hasSum_iff_tendsto_nat hs).2
  change Tendsto (fun n => ∑ j ∈ Finset.range n,
    centeredMass (stageScale j) (counts u j).val i) atTop (𝓝 (u.val i))
  simp only [sum_centeredMass_range]
  simpa only [sub_zero] using tendsto_const_nhds.sub (residual_tendsto u i)

private theorem chosen_atoms_tsum (u : Residual 0) (i : Fin 3) :
    (∑' s : Slots u, atom (slotIndex u s) i) = center i + u.val i := by
  have fiber (n : ℕ) : HasSum (fun s : StageSlot u n => atom (slotIndex u ⟨n, s⟩) i)
      (blockSum (fun k => atom k i) n (counts u n) + atom (reserveIndex n) i) := by
    rw [← sum_slot_fiber]
    exact hasSum_fintype _ _
  have hchosen := (chosen_atoms_summable u i).hasSum.sigma fiber
  have hhalf := ((all_block_atoms_summable i).hasSum.div_const 2)
  have h := ((centered_hasSum u i).add hhalf).add ((reserve_atoms_summable i).hasSum)
  have h' : HasSum (fun n => blockSum (fun k => atom k i) n (counts u n) + atom (reserveIndex n) i)
      (center i + u.val i) := by
    convert h using 1
    · funext n
      change _ = (blockMass (stageScale n) (counts u n).val i -
        blockMass (stageScale n) fullCounts.val i / 2) +
        blockMass (stageScale n) fullCounts.val i / 2 + atom (reserveIndex n) i
      unfold blockSum blockMass
      ring
    · unfold center
      ring
  exact hchosen.unique h'

private noncomputable def selectedSet (u : Residual 0) : Set ℕ := Set.range (slotIndex u)

private noncomputable def slotEquiv (u : Residual 0) : Slots u ≃ selectedSet u :=
  Equiv.ofInjective (slotIndex u) (slotIndex_injective u)

private theorem selected_positive (u : Residual 0) {n : ℕ} (hn : n ∈ selectedSet u) : 0 < n := by
  obtain ⟨s, rfl⟩ := hn
  exact (scale_pos s.1).trans_le (slotIndex_bounds u s).1

private theorem selected_infinite (u : Residual 0) : (selectedSet u).Infinite :=
  Set.infinite_range_of_injective (slotIndex_injective u)

private theorem selected_reciprocal_summable (u : Residual 0) (r : ℕ) :
    Summable (fun n : selectedSet u => reciprocal r n.val) := by
  apply (slotEquiv u).summable_iff.mp
  exact slots_summable u (reciprocal r) 1 zero_le_one (reciprocal_nonneg r)
    (fun j n hn => reciprocal_le r _ n (scale_pos j) hn)

private theorem selected_atoms_tsum (u : Residual 0) (i : Fin 3) :
    (∑' n : selectedSet u, atom n.val i) = center i + u.val i := by
  rw [← (slotEquiv u).tsum_eq (fun n : selectedSet u => atom n.val i)]
  exact chosen_atoms_tsum u i

private noncomputable def differenceCoordinates (z : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  ![z.1, z.1 - z.2.1, z.1 - 2 * z.2.1 + z.2.2]

private theorem differenceCoordinates_injective : Function.Injective differenceCoordinates := by
  rintro ⟨a, b, c⟩ ⟨x, y, z⟩ h
  have h0 := congrFun h (0 : Fin 3)
  have h1 := congrFun h (1 : Fin 3)
  have h2 := congrFun h (2 : Fin 3)
  change a = x at h0
  change a - b = x - y at h1
  change a - 2 * b + c = x - 2 * y + z at h2
  have h3 : b = y := by linarith
  have h4 : c = z := by linarith
  subst x
  subst y
  subst z
  rfl

private theorem differenceCoordinates_continuous (i : Fin 3) :
    Continuous (fun z : ℝ × ℝ × ℝ => differenceCoordinates z i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.sub (continuous_fst.comp continuous_snd)
  · exact (continuous_fst.sub (continuous_const.mul (continuous_fst.comp continuous_snd))).add
      (continuous_snd.comp continuous_snd)

private theorem differenceCoordinates_selected (u : Residual 0) (i : Fin 3) :
    differenceCoordinates (harmonicTriple (selectedSet u)) i = center i + u.val i := by
  have h0 := selected_reciprocal_summable u 0
  have h1 := selected_reciprocal_summable u 1
  have h2 := selected_reciprocal_summable u 2
  have rep : harmonicTriple (selectedSet u) =
      ((∑' n : selectedSet u, reciprocal 0 n.val),
        (∑' n : selectedSet u, reciprocal 1 n.val),
        (∑' n : selectedSet u, reciprocal 2 n.val)) := by
    simp only [harmonicTriple, reciprocal, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  rw [rep, ← selected_atoms_tsum]
  fin_cases i
  · change (∑' n : selectedSet u, reciprocal 0 n.val) = ∑' n : selectedSet u, atom n.val 0
    apply tsum_congr
    intro n
    simp [reciprocal, atom, moments]
  · change (∑' n : selectedSet u, reciprocal 0 n.val) -
        (∑' n : selectedSet u, reciprocal 1 n.val) = ∑' n : selectedSet u, atom n.val 1
    rw [← h0.tsum_sub h1]
    apply tsum_congr
    intro n
    simpa only [reciprocal, Nat.cast_zero, Nat.cast_one, add_zero] using
      (atom_first_difference n.val (selected_positive u n.property)).symm
  · change (∑' n : selectedSet u, reciprocal 0 n.val) -
          2 * (∑' n : selectedSet u, reciprocal 1 n.val) +
        (∑' n : selectedSet u, reciprocal 2 n.val) = ∑' n : selectedSet u, atom n.val 2
    rw [← h1.tsum_mul_left 2, ← h0.tsum_sub (h1.mul_left 2),
      ← (h0.sub (h1.mul_left 2)).tsum_add h2]
    apply tsum_congr
    intro n
    have e := (atom_second_difference n.val (selected_positive u n.property)).symm
    simp only [reciprocal, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero] at *
    rw [show (2 : ℝ) / ((n.val : ℝ) + 1) = 2 * (1 / ((n.val : ℝ) + 1)) by ring] at e
    exact e

private noncomputable def openBox : Set (ℝ × ℝ × ℝ) :=
  {z | ∀ i : Fin 3, |(stageScale 0 : ℝ) ^ (i.val + 1) *
    (differenceCoordinates z i - center i)| < 640}

private theorem openBox_isOpen : IsOpen openBox := by
  have h (i : Fin 3) : IsOpen {z : ℝ × ℝ × ℝ |
      |(stageScale 0 : ℝ) ^ (i.val + 1) * (differenceCoordinates z i - center i)| < 640} := by
    exact isOpen_lt ((continuous_const.mul
      ((differenceCoordinates_continuous i).sub continuous_const)).abs) continuous_const
  have he : openBox = ⋂ i : Fin 3,
      {z : ℝ × ℝ × ℝ | |(stageScale 0 : ℝ) ^ (i.val + 1) *
        (differenceCoordinates z i - center i)| < 640} := by
    ext z
    simp only [openBox, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite h

private theorem openBox_nonempty : openBox.Nonempty := by
  refine ⟨(center 0, center 0 - center 1, center 2 + center 0 - 2 * center 1), ?_⟩
  intro i
  have e : differenceCoordinates (center 0, center 0 - center 1,
      center 2 + center 0 - 2 * center 1) i = center i := by
    fin_cases i
    · rfl
    · simp [differenceCoordinates]
    · simp [differenceCoordinates]
      ring
  rw [e, sub_self, mul_zero, abs_zero]
  norm_num

/-- Harmonic subseries triples contain a nonempty open set. The index sets are infinite,
exclude zero, and have summable reciprocals. -/
public theorem harmonicTriplesHaveInterior_holds : harmonicTriplesHaveInterior := by
  have h : openBox ⊆ {z : ℝ × ℝ × ℝ | ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧
      Summable (fun n : A => (1 : ℝ) / (n : ℕ)) ∧ z = harmonicTriple A} := by
    intro z hz
    have hu : ∀ i : Fin 3,
        |(stageScale 0 : ℝ) ^ (i.val + 1) * (differenceCoordinates z i - center i)| ≤ 640 :=
      fun i => (hz i).le
    let u : Residual 0 := ⟨fun i => differenceCoordinates z i - center i, hu⟩
    have hzero : 0 ∉ selectedSet u := fun h => (Nat.lt_irrefl 0) (selected_positive u h)
    refine ⟨selectedSet u, selected_infinite u, hzero, ?_, ?_⟩
    · simpa only [reciprocal, Nat.cast_zero, add_zero] using selected_reciprocal_summable u 0
    · apply differenceCoordinates_injective
      funext i
      rw [differenceCoordinates_selected u i]
      change differenceCoordinates z i = center i + (differenceCoordinates z i - center i)
      ring
  exact openBox_nonempty.mono ((subset_interior_iff_isOpen.mpr openBox_isOpen).trans
    (interior_mono h))

end MathlibExt.NumberTheory.HarmonicSubseriesTripleInteriorErdosProblem268Wanted
