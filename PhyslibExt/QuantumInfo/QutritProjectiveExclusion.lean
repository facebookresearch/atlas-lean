/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.InnerProductSpace.GramEquivalence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# When can an orthogonal qutrit measurement exclude three pure states?

## i. Overview

For three normalized vectors in $\mathbb C^3$, an orthonormal measurement excludes the
family if every possible outcome has Born probability zero for at least one vector. When no
two states are orthogonal, the outcomes can be labelled so that state $i$ has probability
zero on outcome $i$. If $x,y,z$ are the three squared pairwise overlaps, such a measurement
exists exactly when $x+y+z+2\sqrt{xyz}\le 1$. Equality is included. No span or independence
hypothesis is needed, and no claim about general POVMs is made.

In an excluding basis the squared column entries are $(0,a,1-a)$, $(1-b,0,b)$ and
$(c,1-c,0)$. Each pair of columns overlaps in just one coordinate. Conversely the inequality
provides admissible $a,b,c$ by a quadratic root. Giving three nonzero entries the phases of
the actual inner products reproduces the entire complex Gram matrix. Thus the phase of the
triple product does not affect exclusion for a given physical triple; the criterion does not
say that arbitrary proposed Gram phases describe physical states.

## ii. Key results

* `QutritExclusion.exclusion_iff_labelled` shows that the states ruled out by the three
  outcomes can be chosen bijectively when all three inputs are pairwise nonorthogonal.
* `QutritExclusion.projective_exclusion_iff` gives the sharp overlap criterion, with no
  linear independence or reality assumption on the three input states.

## iii. Table of contents

* A. Born probabilities and overlap parameters
* B. Hollow columns and their full complex Gram matrix
* C. Labelling the excluded states and the closed criterion

## iv. References

C. M. Caves, C. A. Fuchs and R. Schack, *Conditions for compatibility of quantum state
assignments*, Phys. Rev. A 66 (2002), 062111,
[DOI](https://doi.org/10.1103/PhysRevA.66.062111), read in
[arXiv:quant-ph/0206110v1](https://arxiv.org/pdf/quant-ph/0206110v1), §V.B, (16)–(21),
pp. 12–13, and (22)–(28), pp. 13–14. Caves, Fuchs and Schack print a strict discriminant
inequality in (23), (26) and (28). This projective prediction criterion is distinct from the
prior-support compatibility criterion in (12), p. 10.

B. C. Stacey, *SIC-POVMs and Compatibility among Quantum States*, read in
[arXiv:1404.3774v4](https://arxiv.org/pdf/1404.3774v4#page=3), §I, (9)–(10), p. 3,
states the equivalence with a non-strict discriminant inequality and identifies the correction
to CFS (28). At the start of §II, (11), p. 3, Stacey identifies $x=y=z=1/4$ on the boundary.
The proof here handles the double root explicitly, and the test realizes the boundary with an
embedded rank-two trine.
-/

@[expose] public section

noncomputable section

open Complex Finset
open scoped InnerProductSpace

namespace QutritExclusion

local notation "Q" => Fin 3
local notation "E" => EuclideanSpace ℂ (Fin 3)

/-! ## A. Born probabilities and overlap parameters -/

/-- **Squared pure-state overlap.** For two normalized qutrit vectors $v,w$, the
squared overlap is $|\langle v,w\rangle|^2$, independent of either global phase.

Source: C. M. Caves, C. A. Fuchs and R. Schack, *Conditions for compatibility of quantum state
assignments*, Phys. Rev. A 66 (2002), 062111, [DOI](https://doi.org/10.1103/PhysRevA.66.062111),
read in [arXiv:quant-ph/0206110v1](https://arxiv.org/pdf/quant-ph/0206110v1#page=12),
§V.B, (16)–(19), pp. 12–13. -/
def overlapSq (v w : E) : ℝ :=
  Complex.normSq ⟪v, w⟫_ℂ

/-- **Born probability in an orthonormal basis.** For a normalized qutrit state,
the probability of measurement outcome $j$ is the squared modulus of the state's coordinate
along the $j$-th basis vector.

Source: C. M. Caves, C. A. Fuchs and R. Schack, *Conditions for compatibility of quantum state
assignments*, Phys. Rev. A 66 (2002), 062111, [DOI](https://doi.org/10.1103/PhysRevA.66.062111),
read in [arXiv:quant-ph/0206110v1](https://arxiv.org/pdf/quant-ph/0206110v1#page=12),
§V.B, (16)–(19), pp. 12–13. -/
def bornProbability (b : OrthonormalBasis Q ℂ E) (v : E) (j : Q) : ℝ :=
  Complex.normSq (b.repr v j)

/-- **Labelled projective exclusion.** An orthonormal basis of the full qutrit space
can be labelled so that outcome $i$ has zero Born probability on input state $i$, for each
of the three normalized inputs.

Source: C. M. Caves, C. A. Fuchs and R. Schack, *Conditions for compatibility of quantum state
assignments*, Phys. Rev. A 66 (2002), 062111, [DOI](https://doi.org/10.1103/PhysRevA.66.062111),
read in [arXiv:quant-ph/0206110v1](https://arxiv.org/pdf/quant-ph/0206110v1#page=12),
§V.B, (16)–(19), pp. 12–13. -/
def HasLabelledExclusion (ψ : Q → E) : Prop :=
  ∃ b : OrthonormalBasis Q ℂ E, ∀ i, bornProbability b (ψ i) i = 0

/-- **Projective exclusion of a triple.** There is an orthonormal measurement of
three outcomes such that each outcome has zero probability for at least one of the three
normalized input states. This does not assume distinct labels for the excluded states.

Source: C. M. Caves, C. A. Fuchs and R. Schack, *Conditions for compatibility of quantum state
assignments*, Phys. Rev. A 66 (2002), 062111, [DOI](https://doi.org/10.1103/PhysRevA.66.062111),
read in [arXiv:quant-ph/0206110v1](https://arxiv.org/pdf/quant-ph/0206110v1#page=12),
§V.B, (16)–(19), pp. 12–13. -/
def HasProjectiveExclusion (ψ : Q → E) : Prop :=
  ∃ b : OrthonormalBasis Q ℂ E, ∀ j, ∃ i, bornProbability b (ψ i) j = 0

/-- **Closed overlap condition.** For squared overlaps $x,y,z$, the sum of the three
overlaps and twice their geometric product square root is at most one:
$x+y+z+2\sqrt{xyz}\le 1$.

Source: C. M. Caves, C. A. Fuchs and R. Schack, *Conditions for compatibility of quantum state
assignments*, Phys. Rev. A 66 (2002), 062111, [DOI](https://doi.org/10.1103/PhysRevA.66.062111),
read in [arXiv:quant-ph/0206110v1](https://arxiv.org/pdf/quant-ph/0206110v1#page=13),
§V.B, (17)–(21), pp. 12–13, and (23), (26), (28), pp. 13–14.
CFS give the projective criterion and print a strict inequality in (28).

Source: B. C. Stacey, *SIC-POVMs and Compatibility among Quantum States*,
[arXiv:1404.3774v4](https://arxiv.org/pdf/1404.3774v4#page=3), §I, (9)–(10), p. 3,
states the closed discriminant condition and the equivalence; §II, (11), p. 3, gives the
boundary value $x=y=z=1/4$. -/
def OverlapCondition (x y z : ℝ) : Prop :=
  x + y + z + 2 * Real.sqrt (x * y * z) ≤ 1

/-- Three interior probabilities realizing the prescribed overlaps by hollow columns. -/
private def params (a b c x y z : ℝ) : Prop :=
  a ∈ Set.Ioo (0 : ℝ) 1 ∧
    b ∈ Set.Ioo (0 : ℝ) 1 ∧
      c ∈ Set.Ioo (0 : ℝ) 1 ∧ x = (1 - a) * b ∧ y = (1 - b) * c ∧ z = (1 - c) * a

private lemma required {a b c x y z : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hx : x = (1 - a) * b)
    (hy : y = (1 - b) * c) (hz : z = (1 - c) * a) : OverlapCondition x y z := by
  let A := a * b * c; let B := (1 - a) * (1 - b) * (1 - c)
  have h : 1 - x - y - z = A + B := by dsimp [A, B]; rw [hx, hy, hz]; ring
  have e : x * y * z = A * B := by dsimp [A, B]; rw [hx, hy, hz]; ring
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg ha.1 hb.1) hc.1
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))
      (sub_nonneg.mpr hc.2)
  have le : 2 * Real.sqrt (A * B) ≤ A + B := by
    apply (sq_le_sq₀ (by positivity) (add_nonneg hA hB)).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA hB)]; nlinarith [sq_nonneg (A - B)]
  unfold OverlapCondition; rw [e]; linarith

private lemma roots {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hg : OverlapCondition x y z) : ∃ a b c, params a b c x y z := by
  unfold OverlapCondition at hg; have hxyz := Real.sq_sqrt (le_of_lt (mul_pos (mul_pos hx hy) hz))
  have h0 := Real.sqrt_nonneg (x * y * z); have hq : 0 ≤ 1 - x - y - z := by linarith
  let A := 1 - y; let B := 1 - x - y + z; let C := z * (1 - x)
  let D := B ^ 2 - 4 * A * C
  have hA : 0 < A := by dsimp [A]; linarith
  have dD : D = (1 - x - y - z) ^ 2 - 4 * x * y * z := by dsimp [D, B, A, C]; ring
  have hd : 0 ≤ D := by
    rw [dD]; have hle : 2 * Real.sqrt (x * y * z) ≤ 1 - x - y - z := by linarith
    have hh := (sq_le_sq₀ (by positivity) hq).mpr hle; rw [mul_pow, hxyz] at hh
    linarith
  let a := (B - Real.sqrt D) / (2 * A)
  have v1 : 0 < B - 2 * A * z := by dsimp [A, B]; nlinarith [mul_pos hy hz]
  have v2 : B < 2 * A * (1 - x) := by dsimp [A, B]; nlinarith [mul_pos hx hy]
  have hdiff : (B - 2 * A * z) ^ 2 - D = 4 * A * (y * z * (1 - z)) := by
    dsimp [D, B, A, C]; ring
  have zz : 0 < 1 - z := by linarith
  have hroot : Real.sqrt D < B - 2 * A * z := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) v1.le).mp; rw [Real.sq_sqrt hd]
    nlinarith [mul_pos hA (mul_pos (mul_pos hy hz) zz)]
  have hza : z < a := by dsimp [a]; apply (lt_div_iff₀ (by positivity)).mpr; linarith
  have hax : a < 1 - x := by
    dsimp [a]; apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.sqrt_nonneg D]
  have hp : A * a ^ 2 - B * a + C = 0 := by
    have he : (2 * A) * a = B - Real.sqrt D := by dsimp [a]; field_simp
    have he2 := congrArg (· ^ 2) (show Real.sqrt D = B - 2 * A * a by linarith [he])
    rw [Real.sq_sqrt hd] at he2
    have he3 : A * (A * a ^ 2 - B * a + C) = 0 := by
      dsimp [D] at he2
      linear_combination -he2 / 4
    exact (mul_eq_zero.mp he3).resolve_left (ne_of_gt hA)
  let b := x / (1 - a); let c := 1 - z / a; have ha0 : 0 < a := lt_trans hz hza
  have ha1 : 0 < 1 - a := by linarith
  have hb0 : 0 < b := div_pos hx ha1
  have hb1 : b < 1 := by dsimp [b]; apply (div_lt_one ha1).mpr; linarith
  have hc0 : 0 < c := by
    dsimp [c]; have hh : z / a < 1 := (div_lt_one ha0).mpr hza
    linarith
  refine
    ⟨a, b, c,
      ⟨⟨ha0, by linarith⟩, ⟨hb0, hb1⟩, ⟨hc0, by dsimp [c]; linarith [div_pos hz ha0]⟩,
        ?_, ?_, ?_⟩⟩
  · dsimp [b]; field_simp
  · dsimp [b, c]; field_simp; dsimp [A, B, C] at hp; linear_combination hp
  · dsimp [c]; field_simp; ring

/-! ## B. Hollow columns and their full complex Gram matrix -/

private lemma inner3 (v w : E) :
    ⟪v, w⟫_ℂ = star (v 0) * w 0 + star (v 1) * w 1 + star (v 2) * w 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

private lemma energy (v : E) (hn : ‖v‖ = 1) :
    Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (v 2) = 1 := by
  have e := congrArg Complex.re (inner3 v v); rw [inner_self_eq_norm_sq_to_K, hn] at e
  simpa [Complex.sq_norm, Complex.mul_re, Complex.normSq_apply, Complex.star_def] using
    e.symm

private lemma zeroBorn (b : OrthonormalBasis Q ℂ E) (v : E) (j : Q) :
    bornProbability b v j = 0 ↔ b.repr v j = 0 :=
  Complex.normSq_eq_zero

private lemma necessary (ψ : Q → E) (hn : ∀ i, ‖ψ i‖ = 1) (he : HasLabelledExclusion ψ) :
    OverlapCondition (overlapSq (ψ 0) (ψ 1)) (overlapSq (ψ 1) (ψ 2))
        (overlapSq (ψ 0) (ψ 2)) := by
  obtain ⟨e, he⟩ := he; let v : Q → E := fun i ↦ e.repr (ψ i)
  have hv (i : Q) : v i i = 0 := (zeroBorn ..).mp (he i)
  have n (i : Q) := energy (v i) (by simp [v, hn]); have n0 := n 0; have n1 := n 1
  have n2 := n 2; rw [hv 0] at n0; rw [hv 1] at n1; rw [hv 2] at n2
  simp only [map_zero, zero_add, add_zero] at n0 n1 n2
  have g (i j : Q) : ⟪ψ i, ψ j⟫_ℂ = ⟪v i, v j⟫_ℂ := (e.repr.inner_map_map ..).symm
  let a := Complex.normSq (v 0 1); let b := Complex.normSq (v 1 2)
  let c := Complex.normSq (v 2 0)
  have aa : Complex.normSq (v 0 2) = 1 - a := by dsimp [a]; linarith
  have bb : Complex.normSq (v 1 0) = 1 - b := by dsimp [b]; linarith
  have cc : Complex.normSq (v 2 1) = 1 - c := by dsimp [c]; linarith
  apply required (a := a) (b := b) (c := c)
  · exact ⟨Complex.normSq_nonneg _, by linarith [Complex.normSq_nonneg (v 0 2)]⟩
  · exact ⟨Complex.normSq_nonneg _, by linarith [Complex.normSq_nonneg (v 1 0)]⟩
  · exact ⟨Complex.normSq_nonneg _, by linarith [Complex.normSq_nonneg (v 2 1)]⟩
  all_goals
    unfold overlapSq; rw [g, inner3]
    simp [hv, Complex.normSq_mul, aa, bb, cc, a, b, c, mul_comm]

/-- A qutrit column in computational coordinates. -/
private def col (x y z : ℂ) : E :=
  WithLp.toLp 2 ![x, y, z]

private lemma gram3 (x y z a b c : ℂ) :
    ⟪col x y z, col a b c⟫_ℂ = star x * a + star y * b + star z * c :=
  inner3 ..

/-- Three zero-diagonal columns carrying the prescribed complex off-diagonal inner products. -/
private def hollow (a b : ℝ) (g12 g23 g13 : ℂ) : Q → E :=
  ![col 0 (Real.sqrt a) (Real.sqrt (1 - a)),
    col (Real.sqrt (1 - b)) 0 (g12 / (Real.sqrt (1 - a) : ℂ)),
    col (g23 / (Real.sqrt (1 - b) : ℂ)) (g13 / (Real.sqrt a : ℂ)) 0]

set_option maxHeartbeats 900000 in
-- Check the nine complex Gram entries before extending the span isometry.
private lemma suff (ψ : Q → E) (hn : ∀ i, ‖ψ i‖ = 1) {a b c : ℝ}
    (hh : params a b c (overlapSq (ψ 0) (ψ 1)) (overlapSq (ψ 1) (ψ 2)) (overlapSq (ψ 0) (ψ 2))) :
    HasLabelledExclusion ψ := by
  rcases hh with ⟨ha, hb, hc, hx, hy, hz⟩; let g (i j : Q) := ⟪ψ i, ψ j⟫_ℂ
  let v := hollow a b (g 0 1) (g 1 2) (g 0 2)
  have ea : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.1.le
  have ef : (Real.sqrt (1 - a)) ^ 2 = 1 - a := Real.sq_sqrt (sub_nonneg.mpr ha.2.le)
  have ek : (Real.sqrt (1 - b)) ^ 2 = 1 - b := Real.sq_sqrt (sub_nonneg.mpr hb.2.le)
  have a0 : (Real.sqrt a : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ha.1).ne'
  have f0 : (Real.sqrt (1 - a) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (sub_pos.mpr ha.2)).ne'
  have k0 : (Real.sqrt (1 - b) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (sub_pos.mpr hb.2)).ne'
  have ne (x : ℝ) : Complex.normSq (x : ℂ) = x ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  have n1 : Complex.normSq (g 0 1 / (Real.sqrt (1 - a) : ℂ)) = b := by
    rw [Complex.normSq_div, ne, ef]; apply (div_eq_iff (sub_pos.mpr ha.2).ne').mpr
    exact hx.trans (mul_comm ..)
  have n2 : Complex.normSq (g 1 2 / (Real.sqrt (1 - b) : ℂ)) = c := by
    rw [Complex.normSq_div, ne, ek]; apply (div_eq_iff (sub_pos.mpr hb.2).ne').mpr
    exact hy.trans (mul_comm ..)
  have n3 : Complex.normSq (g 0 2 / (Real.sqrt a : ℂ)) = 1 - c := by
    rw [Complex.normSq_div, ne, ea]; apply (div_eq_iff ha.1.ne').mpr; exact hz
  have norms (i : Q) : ‖v i‖ = 1 := by
    have h :
      Complex.normSq (v i 0) + Complex.normSq (v i 1) + Complex.normSq (v i 2) = 1 := by
      fin_cases i <;> simp [v, hollow, col, ne, ea, ef, ek, n1, n2, n3]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Complex.sq_norm, one_pow]; exact h
  have eq01 : ⟪v 0, v 1⟫_ℂ = g 0 1 := by
    change ⟪col .., col ..⟫_ℂ = _; rw [gram3]
    simp; field_simp
  have eq12 : ⟪v 1, v 2⟫_ℂ = g 1 2 := by
    change ⟪col .., col ..⟫_ℂ = _; rw [gram3]
    simp; field_simp
  have eq02 : ⟪v 0, v 2⟫_ℂ = g 0 2 := by
    change ⟪col .., col ..⟫_ℂ = _; rw [gram3]
    simp; field_simp
  have dg (i : Q) : ⟪v i, v i⟫_ℂ = g i i := by
    simp [g, inner_self_eq_norm_sq_to_K, hn, norms]
  have flip {i j : Q} (h : ⟪v i, v j⟫_ℂ = g i j) : ⟪v j, v i⟫_ℂ = g j i := by
    simpa only [g, inner_conj_symm] using congrArg (starRingEnd ℂ) h
  have same (i j : Q) : ⟪ψ i, ψ j⟫_ℂ = ⟪v i, v j⟫_ℂ := by
    symm; fin_cases i <;> fin_cases j
    · exact dg 0
    · exact eq01
    · exact eq02
    · exact flip eq01
    · exact dg 1
    · exact eq12
    · exact flip eq02
    · exact flip eq12
    · exact dg 2
  obtain ⟨U, hU⟩ := LinearIsometryEquiv.exists_apply_eq_of_inner_eq ψ v same
  refine ⟨⟨U⟩, fun i ↦ (zeroBorn ..).mpr ?_⟩; change U (ψ i) i = 0; rw [hU]
  fin_cases i <;> rfl

/-! ## C. Labelling the excluded states and the closed criterion -/

/-- **Distinct excluded outcomes.** For three normalized, pairwise nonorthogonal
qutrit states, a measurement in an orthonormal basis rules out some state on every outcome
if and only if it can be labelled to rule out input $i$ on outcome $i$. If one state were
excluded twice, another state excluded on the remaining outcome would be orthogonal to it.

Source: C. M. Caves, C. A. Fuchs and R. Schack, *Conditions for compatibility of quantum state
assignments*, Phys. Rev. A 66 (2002), 062111, [DOI](https://doi.org/10.1103/PhysRevA.66.062111),
read in [arXiv:quant-ph/0206110v1](https://arxiv.org/pdf/quant-ph/0206110v1#page=12),
§V.B, (16)–(19), pp. 12–13. -/
lemma exclusion_iff_labelled (ψ : Q → E) (hn : ∀ i, ‖ψ i‖ = 1)
    (pair : Pairwise fun i j ↦ ⟪ψ i, ψ j⟫_ℂ ≠ 0) :
    HasProjectiveExclusion ψ ↔ HasLabelledExclusion ψ := by
  constructor
  · rintro ⟨b, h⟩; choose f hf using h
    have nz (i j : Q) : ⟪ψ i, ψ j⟫_ℂ ≠ 0 := by
      by_cases e : i = j
      · subst j; simp [inner_self_eq_norm_sq_to_K, hn]
      · exact pair e
    have inj : Function.Injective f := by
      intro j k hjk; by_contra ne
      have coverage :
        ∀ j k : Fin 3, j ≠ k → ∃ t : Fin 3, ∀ l : Fin 3, l = j ∨ l = k ∨ l = t := by
        decide
      obtain ⟨t, ht⟩ := coverage j k ne
      apply nz (f j) (f t); rw [← b.repr.inner_map_map]
      change (∑ l : Q, b.repr (ψ (f t)) l * star (b.repr (ψ (f j)) l)) = 0
      apply sum_eq_zero; intro l _; rcases ht l with ej | ek | et
      · subst l; rw [(zeroBorn ..).mp (hf j), star_zero, mul_zero]
      · subst l; rw [hjk, (zeroBorn ..).mp (hf k), star_zero, mul_zero]
      · subst l; rw [(zeroBorn ..).mp (hf t), zero_mul]
    let e : Q ≃ Q := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
    refine ⟨b.reindex e, fun i ↦ ?_⟩; have hj := hf (e.symm i)
    change bornProbability b (ψ (e (e.symm i))) (e.symm i) = 0 at hj
    rw [e.apply_symm_apply] at hj
    simpa only [bornProbability, OrthonormalBasis.repr_reindex] using hj
  · rintro ⟨b, h⟩; exact ⟨b, fun j ↦ ⟨j, h j⟩⟩

/-- **Projective exclusion of three pure qutrits.** Let three normalized qutrit
vectors have pairwise nonzero inner products, with squared moduli $x,y,z$. There exists an
orthonormal basis measurement for which every outcome is impossible on at least one input
if and only if $x+y+z+2\sqrt{xyz}\le 1$. The criterion depends on no additional phase and
also applies to triples spanning less than three dimensions. It concerns rank-one orthogonal
projectors, not arbitrary POVMs.

Source: C. M. Caves, C. A. Fuchs and R. Schack, *Conditions for compatibility of quantum state
assignments*, Phys. Rev. A 66 (2002), 062111, [DOI](https://doi.org/10.1103/PhysRevA.66.062111),
read in [arXiv:quant-ph/0206110v1](https://arxiv.org/pdf/quant-ph/0206110v1#page=13),
§V.B, (17)–(21), pp. 12–13, and (23), (26), (28), pp. 13–14.
CFS give the projective criterion and print a strict inequality in (28).

Source: B. C. Stacey, *SIC-POVMs and Compatibility among Quantum States*,
[arXiv:1404.3774v4](https://arxiv.org/pdf/1404.3774v4#page=3), §I, (9)–(10), p. 3,
states the closed discriminant condition and the equivalence; §II, (11), p. 3, gives the
boundary value $x=y=z=1/4$. The proof here includes the double root, and the test uses an explicit
rank-two trine. -/
theorem projective_exclusion_iff (ψ : Q → E) (hn : ∀ i, ‖ψ i‖ = 1)
    (pair : Pairwise fun i j ↦ ⟪ψ i, ψ j⟫_ℂ ≠ 0) :
    HasProjectiveExclusion ψ ↔
      OverlapCondition (overlapSq (ψ 0) (ψ 1)) (overlapSq (ψ 1) (ψ 2))
        (overlapSq (ψ 0) (ψ 2)) := by
  rw [exclusion_iff_labelled ψ hn pair]; refine ⟨necessary ψ hn, fun h ↦ ?_⟩
  have pos (i j : Q) (e : i ≠ j) : 0 < overlapSq (ψ i) (ψ j) :=
    Complex.normSq_pos.mpr (pair e)
  obtain ⟨a, b, c, hp⟩ :=
    roots (pos 0 1 (by decide)) (pos 1 2 (by decide)) (pos 0 2 (by decide)) h
  exact suff ψ hn hp

end QutritExclusion
