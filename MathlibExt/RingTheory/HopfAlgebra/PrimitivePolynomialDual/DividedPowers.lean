/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PrimitivePolynomialDual.Even
public import Mathlib.RingTheory.DividedPowerAlgebra.Init

/-!
# Rank-one divided powers as a restricted convolution algebra

Use the universal divided power algebra, including in rings with torsion. The inverse
comparison is determined by the values on powers and does not divide by factorials.
-/

public noncomputable section

open Polynomial WithConv Finsupp DividedPowerAlgebra
open scoped PrimitivePolynomialDual

namespace PrimitivePolynomialDual

variable (R : Type*) [CommRing R]
abbrev Gamma := DividedPowerAlgebra R R
abbrev gamma (n : ℕ) : Gamma R := dp R n (1 : R)

private def basisImage (i : ℕ × R) : finiteDual R := i.2 ^ i.1 • alpha R i.1

private lemma image_mul (n m : ℕ) (a b : R) :
    basisImage R (n, a) * basisImage R (m, b) =
      (n + m).choose n • ((a ^ n * b ^ m) • alpha R (n + m)) := by
  change (_ • _) * (_ • _) = _
  rw [smul_mul_smul_comm, alpha_mul, smul_comm]

private lemma image_add (n : ℕ) (a b : R) : basisImage R (n, a + b) =
    ∑ ij ∈ Finset.antidiagonal n, basisImage R (ij.1, a) * basisImage R (ij.2, b) := by
  change (a + b) ^ n • alpha R n = _
  rw [(Commute.all a b).add_pow', Finset.sum_smul]; apply Finset.sum_congr rfl
  intro ij hij; have he := Finset.mem_antidiagonal.mp hij
  rw [image_mul, he, smul_assoc]

/-- **Divided powers evaluate as coefficient functionals.** The rank-one divided power
algebra maps to the restricted convolution algebra of the even primitive polynomial generator.
The $n$th divided power of $r$ maps to $r^n$ times the $n$th coefficient functional.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed pp. 290–291. The comparison on arbitrary
scalar multiples of the generator uses the defining divided power relations. -/
def evaluate : Gamma R →ₐ[R] finiteDual R :=
  DividedPowerAlgebra.lift' (f := basisImage R)
    (fun a => by simp [basisImage, alpha_zero])
    (fun n r a => by simp [basisImage, smul_eq_mul, mul_pow, mul_smul])
    (fun n m a => by rw [image_mul]; simp [basisImage, pow_add]) (image_add R)

lemma evaluate_dp (n : ℕ) (a : R) : evaluate R (dp R n a) = a ^ n • alpha R n :=
  lift'_apply_dp ..

lemma evaluate_gamma (n : ℕ) : evaluate R (gamma R n) = alpha R n := by
  rw [gamma, evaluate_dp, one_pow, one_smul]

private abbrev form := linearCombination R (gamma R)
private abbrev series := linearCombination R (alpha R)

private lemma eval_form (v : ℕ →₀ R) : evaluate R (form R v) = series R v := by
  suffices h : (evaluate R).toLinearMap.comp (form R) = series R from LinearMap.congr_fun h v
  apply lhom_ext; intro i a
  change evaluate R (form R (single i a)) = _
  rw [form, linearCombination_single, map_smul, evaluate_gamma, series, linearCombination_single]

private lemma read_series (v : ℕ →₀ R) (n : ℕ) : (series R v).val (X ^ n) = v n := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => change _ = f n + g n; rw [map_add]; exact congrArg₂ (· + ·) hf hg
  | single i r =>
    rw [series, linearCombination_single]; change r * (reader R i (X ^ n)) = _
    rw [reader_power]; by_cases h : i = n
    · subst i; simp
    · simp [Ne.symm h]

private lemma series_onto (g : finiteDual R) : ∃ v, series R v = g := by
  obtain ⟨N, hN⟩ := g.property
  let v := (Finset.range (N + 1)).sum fun i => single i (g.val (X ^ i))
  refine ⟨v, Subtype.ext (dual_ext R fun n => ?_)⟩; rw [read_series]
  by_cases hn : n < N + 1
  · simp [v, finsetSum_apply, single_apply, Finset.mem_range.mpr hn]
  · rw [hN n (by omega)]; simp [v, finsetSum_apply, single_apply, hn]

private lemma form_onto : Function.Surjective (form R) := by
  intro a; induction a using DividedPowerAlgebra.induction_on with
  | C a => exact ⟨single 0 a, by rw [form, linearCombination_single, gamma, dp_zero,
      Algebra.smul_def, mul_one]⟩
  | add a b ha hb => obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb; exact ⟨u + v, map_add ..⟩
  | dp z n a hz =>
    obtain ⟨u, rfl⟩ := hz
    change form R u * dp R n a ∈ Set.range (form R)
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add f g hf hg =>
      obtain ⟨v, hv⟩ := hf; obtain ⟨w, hw⟩ := hg
      exact ⟨v + w, by rw [map_add, map_add, add_mul, hv, hw]⟩
    | single i r =>
      have h : dp R n a = a ^ n • gamma R n := by
        simpa [gamma] using (dp_smul (r := a) (m := (1 : R)) (n := n))
      let c : R := (r * a ^ n) * (i + n).choose i
      refine ⟨single (i + n) c, ?_⟩
      rw [form, linearCombination_single, linearCombination_single, h, smul_mul_smul_comm,
        gamma, dp_mul]; simp [c, ← Nat.cast_smul_eq_nsmul R, mul_smul]

/-- **The even primitive polynomial's graded dual is the divided power algebra.**
The functionals supported in finitely many degrees, with multiplication dual to the primitive
coproduct, form an algebra isomorphic to the universal divided power algebra on one generator.
The coefficient of $X^n$ corresponds to its $n$th divided power, without a characteristic
or torsion-freeness assumption on the commutative coefficient ring.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed pp. 290–291. -/
def evenEquiv : Gamma R ≃ₐ[R] finiteDual R := AlgEquiv.ofBijective (evaluate R) ⟨by
  intro a b h; obtain ⟨u, rfl⟩ := form_onto R a; obtain ⟨v, rfl⟩ := form_onto R b
  rw [eval_form, eval_form] at h
  have he : u = v := Finsupp.ext fun n => (read_series R u n).symm.trans
    ((congrArg (fun q : finiteDual R => q.val (X ^ n)) h).trans (read_series R v n))
  rw [he], by intro g; obtain ⟨u, rfl⟩ := series_onto R g; exact ⟨form R u, eval_form R u⟩⟩

lemma evenEquiv_dp (n : ℕ) (r : R) : evenEquiv R (dp R n r) = r ^ n • alpha R n :=
  evaluate_dp R n r

lemma evenEquiv_gamma (n : ℕ) : evenEquiv R (gamma R n) = alpha R n := evaluate_gamma R n

end PrimitivePolynomialDual
