/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlantedClique
import all MathlibExt.Combinatorics.SimpleGraph.PlantedCliqueSeedNeighborhood
import all MathlibExt.Probability.WignerOperatorNorm
import Mathlib.Probability.Moments.SubGaussian

/-!
# The spectral norm of planted-clique noise

Use one independent coordinate for each unordered pair of natural numbers. Restriction to the
first `n` vertices has the graph's finite product law. The plant mask and diagonal give constant
zeros; all remaining entries above the diagonal are centered signs. This lets us apply the
quadratic tail estimate from the Wigner net argument before its exponent is weakened.
-/

open MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator
open MathlibExt.Probability.WignerOperatorNormWanted (real_net_tail)
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem (wignerMatrix)

namespace SimpleGraph

attribute [local instance] graphSingleton

namespace PlantedNoise

private noncomputable def sign (b : Prop) : ℝ := open Classical in if b then 1 else -1

private noncomputable def entry (A : Finset ℕ) (i j : ℕ) (b : Prop) : ℝ :=
  if i = j ∨ i ∈ A ∧ j ∈ A then 0 else sign b

private noncomputable abbrev array (A : Finset ℕ) (i j : ℕ) (ω : Coordinates ℕ) : ℝ :=
  entry A i j (ω s(i, j))

-- On the upper triangle different ordered pairs select different unordered edges.
private lemma independent (A : Finset ℕ) :
    iIndepFun (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => array A p.val.1 p.val.2) (edgeLaw ℕ) := by
  let idx (p : {p : ℕ × ℕ // p.1 ≤ p.2}) := s(p.val.1, p.val.2)
  have hinj : Function.Injective idx := by
    rintro ⟨⟨a,b⟩, hab⟩ ⟨⟨c,d⟩, hcd⟩ he
    apply Subtype.ext
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Prod.ext (le_antisymm hab hcd) (le_antisymm hcd hab)
  have h := iIndepFun_infinitePi (P := edgeCoin (V := ℕ)) (X := fun _ => id)
    (fun _ => measurable_id)
  exact (h.precomp hinj).comp (fun p => entry A p.val.1 p.val.2) (fun _ => Measurable.of_discrete)

private lemma subgaussian (A : Finset ℕ) (i j : ℕ) :
    HasSubgaussianMGF (array A i j) 1 (edgeLaw ℕ) := by
  classical
  have hm : Measurable (entry A i j) := Measurable.of_discrete
  have hc : Measurable (array A i j) := hm.comp (measurable_pi_apply s(i, j))
  have hmean : ∫ ω, array A i j ω ∂edgeLaw ℕ = 0 := by
    change (∫ ω, entry A i j (ω s(i, j)) ∂Measure.infinitePi edgeCoin) = 0
    rw [← integral_map (measurable_pi_apply _).aemeasurable hm.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
    by_cases hz : i = j ∨ i ∈ A ∧ j ∈ A
    · simp [entry, hz]
    · have hd : ¬ s(i, j).IsDiag := fun h => hz (Or.inl (Sym2.mk_isDiag_iff.mp h))
      norm_num [entry, hz, edgeCoin, hd, integral_bernoulliMeasure, sign, fair]
  have hb : ∀ᵐ ω ∂edgeLaw ℕ, array A i j ω ∈ Set.Icc (-1 : ℝ) 1 := by
    apply ae_of_all
    intro ω
    simp only [array, entry, sign]
    split_ifs <;> norm_num
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hc.aemeasurable hb hmean
  norm_num at h
  exact h

private def restrict {n : ℕ} (ω : Coordinates ℕ) (e : Sym2 (Fin n)) := ω (e.map Fin.val)

private lemma restrict_law (n : ℕ) : (edgeLaw ℕ).map (restrict (n := n)) = edgeLaw (Fin n) := by
  change (Measure.infinitePi edgeCoin).map (fun ω (e : Sym2 (Fin n)) => ω (e.map Fin.val)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective Fin.val_injective)]
  congrm Measure.infinitePi (fun e => ?_)
  simp [Sym2.isDiag_map Fin.val_injective]

private lemma as_wigner {n : ℕ} (S : Finset (Fin n)) (ω : Coordinates ℕ) :
    (sample S (restrict ω)).plantedCliqueNoiseMatrix S =
      (wignerMatrix (array (S.image Fin.val)) n ω).map Complex.re := by
  classical
  ext i j
  have hmem (v : Fin n) : (v : ℕ) ∈ S.image Fin.val ↔ v ∈ S := by simp [Fin.val_injective.eq_iff]
  simp only [plantedCliqueNoiseMatrix_apply, sample, forceClique_adj, fromCoordinates,
    fromEdgeSet_adj, Set.mem_ofPred_eq, restrict, Sym2.map_mk, Matrix.map_apply, wignerMatrix,
    Complex.ofReal_re]
  by_cases hij : (i : ℕ) ≤ j
  · simp only [min_eq_left hij, max_eq_right hij, array, entry, hmem, sign, Fin.val_inj,
      Finset.mem_coe]
    split_ifs <;> simp_all
  · have hji := (lt_of_not_ge hij).le
    simp only [min_eq_right hji, max_eq_left hji, array, entry, hmem, sign, Fin.val_inj,
      Finset.mem_coe, Sym2.eq_swap (a := (j : ℕ)) (b := (i : ℕ))]
    split_ifs <;> simp_all <;> grind

private lemma noise_bound {n : ℕ} (S : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    ((plantedCliqueModel n).conditionalLaw S).toMeasure.real
      {G | 18 * (√n + t) < ‖G.plantedCliqueNoiseMatrix S‖} ≤ exp (-t ^ 2) := by
  classical
  let a := 18 * (√n + t)
  have he : Measurable (restrict (n := n)) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hpush : plantedMeasure S = (edgeLaw ℕ).map (sample S ∘ restrict) := by
    rw [plantedMeasure_coordinates, ← restrict_law n, Measure.map_map (measurable_of_finite _) he]
  change (plantedMeasure S).real {G | a < ‖G.plantedCliqueNoiseMatrix S‖} ≤ _
  rw [hpush, map_measureReal_apply ((measurable_of_finite (sample S)).comp he)
    MeasurableSet.of_discrete]
  have hb := real_net_tail (independent (S.image Fin.val)) (fun i j _ => subgaussian _ i j) n
    (t := a) (by dsimp [a]; positivity)
  calc
    _ = (edgeLaw ℕ).real {ω | a < ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((wignerMatrix (array (S.image Fin.val)) n ω).map Complex.re)‖} := by
      congr 1
      ext ω
      change a < ‖(sample S (restrict ω)).plantedCliqueNoiseMatrix S‖ ↔ _
      rw [as_wigner, Matrix.cstar_norm_def]
      rfl
    _ ≤ _ := hb
    _ ≤ exp (-t ^ 2) := by
      have h9 : (9 : ℝ) ≤ exp 4 := by
        have h3 := add_one_le_exp (2 : ℝ)
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
        nlinarith [mul_self_le_mul_self (by norm_num : 0 ≤ (3 : ℝ)) (by linarith : 3 ≤ exp 2)]
      calc
        _ ≤ (exp 4 ^ n) ^ 2 * exp (-(a / 2) ^ 2 / 8) := by gcongr
        _ ≤ _ := by
          rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
          dsimp [a]
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), mul_nonneg (sqrt_nonneg n) ht, sq_nonneg t]

end PlantedNoise

/-- **Spectral norm of planted-clique noise.** There is an absolute constant $C>0$ such that for
all $n\ge1$, every fixed planted set $S$, and every $t>0$, the signed noise matrix $W$ of
$G(n,1/2,S)$ satisfies $\Pr[\lVert W\rVert_{2\to2}>C(\sqrt n+t)]\le 4e^{-t^2}$. Its diagonal
and its $S\times S$ block are zero; every other entry is $+1$ for an edge and $-1$ for a nonedge.
In particular, $\Pr[\lVert W\rVert_{2\to2}>2C\sqrt n]\le 4e^{-n}$.

Source: A. S. Bandeira and R. van Handel, *Sharp nonasymptotic bounds on the norm of random
matrices with independent entries*, [Corollary 3.12, p. 20 of the authors' reprint](https://arxiv.org/pdf/1408.6185#page=20).
For a symmetric matrix with independent, symmetrically distributed upper-triangular entries,
the corollary gives a Gaussian norm tail with prefactor $n$, in terms of the largest row sum of
entry variances and a uniform entry bound. The masked planted-clique specialization, the stated
normalization of its tail, and the choice $C=18$ are not stated there and are proved here. -/
public theorem plantedCliqueModel_noise_spectral_tail :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ S : Finset (Fin n),
      let μ := ((plantedCliqueModel n).conditionalLaw S).toMeasure
      (∀ t : ℝ, 0 < t → μ.real {G | C * (√n + t) < ‖G.plantedCliqueNoiseMatrix S‖} ≤
        4 * exp (-t ^ 2)) ∧
      μ.real {G | 2 * C * √n < ‖G.plantedCliqueNoiseMatrix S‖} ≤ 4 * exp (-(n : ℝ)) := by
  refine ⟨18, by norm_num, fun n _ S => ⟨fun t ht => ?_, ?_⟩⟩
  · exact (PlantedNoise.noise_bound S ht.le).trans (by linarith [exp_pos (-t ^ 2)])
  · have h := PlantedNoise.noise_bound S (sqrt_nonneg n)
    rw [sq_sqrt (Nat.cast_nonneg n), show (18 : ℝ) * (√n + √n) = 2 * 18 * √n by ring] at h
    exact h.trans (by linarith [exp_pos (-(n : ℝ))])

end SimpleGraph
