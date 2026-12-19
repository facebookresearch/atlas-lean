/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Bad projective directions of a random generator matrix

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161;
§5.1, Theorem 5.8(1), p. 136. The exercise asks for an existence bound by a random linear code.
The projective counting variable, its exact variance and the finite probability consequences are
derived here, not stated by the exercise. -/

public section

namespace InformationTheory.ProjectiveBadWords

open Finset Projectivization Module
open scoped LinearAlgebra.Projectivization
variable {F : Type*} [Field F] [Fintype F] {k n : ℕ}
private abbrev Mat (F : Type*) (n k : ℕ) := Matrix (Fin n) (Fin k) F
private abbrev W (F : Type*) (k : ℕ) := Fin k → F
private abbrev Line (F : Type*) [Field F] (k : ℕ) := ℙ F (Fin k → F)
private noncomputable local instance : Fintype (Line F k) := Fintype.ofFinite _

private lemma uniform {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) (w : H → ℝ) :
    (univ.expect fun x ↦ w (f x)) = univ.expect w := by
  classical
  let K := Fintype.card f.ker
  have fiber (y : H) : (univ.filter fun x ↦ f x = y).card = K := by
    obtain ⟨a, rfl⟩ := hf y; rw [← Fintype.card_subtype]
    exact Fintype.card_congr (f.fiberEquivKer a)
  have total (g : H → ℝ) : (∑ x, g (f x)) = (K : ℝ) * ∑ y, g y := by
    rw [← sum_fiberwise univ f (fun x ↦ g (f x)), mul_sum]; apply sum_congr rfl; intro y _
    rw [sum_eq_card_nsmul (b := g y) (fun x hx ↦ congrArg g (mem_filter.mp hx).2), fiber,
      nsmul_eq_mul]
  have size := total (fun _ ↦ 1); simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at size
  simp only [Fintype.expect_eq_sum_div_card, total, size]; have hK : 0 < K := Fintype.card_pos
  field_simp

omit [Fintype F] in
private lemma assign {J : Type*} (v : J → W F k) (h : LinearIndependent F v) (w : J → W F n) :
    ∃ M : Mat F n k, ∀ j, M.mulVec (v j) = w j := by
  classical
  let f := (Finsupp.linearCombination F w).comp h.repr
  obtain ⟨g, hg⟩ := f.exists_extend
  refine ⟨Matrix.toLin'.symm g, fun j ↦ ?_⟩
  rw [← Matrix.toLin'_apply, LinearEquiv.apply_symm_apply]
  let u : Submodule.span F (Set.range v) := ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have H := LinearMap.congr_fun hg u
  change g (v j) = f u at H; rw [H]; dsimp only [f, LinearMap.comp_apply]
  rw [h.repr_eq_single j u rfl, Finsupp.linearCombination_single, one_smul]

private noncomputable def atVec (v : W F k) : Mat F n k →ₗ[F] W F n :=
  (LinearMap.applyₗ (R := F) (M₂ := W F n) v).comp Matrix.toLin'.toLinearMap

/-- **One nonzero vector has uniform image.**
Average any real test of $Mx$ over all $n$-by-$k$ matrices over the finite field. For a
fixed nonzero $x$ the result is its uniform average over the output space, including zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161; the hint chooses a random linear map. Uniformity here is proved for its actual coefficient matrices. -/
theorem one (v : Fin k → F) (hv : v ≠ 0) (w : (Fin n → F) → ℝ) :
    (univ.expect fun M : Matrix (Fin n) (Fin k) F ↦ w (M.mulVec v)) = univ.expect w := by
  apply uniform (atVec v).toAddMonoidHom _ w; intro y
  obtain ⟨M, hM⟩ := assign (fun _ : Unit ↦ v) (linearIndependent_unique_iff.mpr hv) (fun _ ↦ y)
  exact ⟨M, hM ()⟩

/-- **Uniform independent outputs on two distinct projective lines.**
For any different projective points choose their standard nonzero representatives. Testing
their two matrix images by any real function has the uniform average over the full ordered
output-pair space. In particular this asserts joint uniformity, not merely uniform marginals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161;
its random-map hint motivates this proof. The pair law on noncollinear directions is derived here
by extending prescribed linear values. -/
theorem two (u v : ℙ F (Fin k → F)) (hu : u ≠ v) (w : (Fin n → F) × (Fin n → F) → ℝ) :
    (univ.expect fun M : Matrix (Fin n) (Fin k) F ↦ w (M.mulVec u.rep, M.mulVec v.rep)) =
      univ.expect w := by
  let f : Fin 2 → W F k := ![u.rep, v.rep]
  have ind : LinearIndependent F f := linearIndependent_fin2.mpr ⟨v.rep_ne_zero, fun a ha ↦ hu (by
    rw [← u.mk_rep, ← v.mk_rep]; exact (mk_eq_mk_iff' F ..).mpr ⟨a, ha⟩)⟩
  apply uniform ((atVec u.rep).prod (atVec v.rep)).toAddMonoidHom _ w
  intro y; obtain ⟨M, hM⟩ := assign f ind ![y.1, y.2]; exact ⟨M, Prod.ext (hM 0) (hM 1)⟩

/-- **Count of bad projective message lines.**
For each line test just one representative under the given coefficient matrix. This
is a line event independent of the representative whenever $B$ is invariant under units;
the moment formulas for this fixed choice work even for a non-invariant test set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161;
the exercise asks about low-weight linear images. This projective count is defined here to avoid
counting scalar copies as independent trials. -/
noncomputable def bad (B : Finset (Fin n → F)) (M : Matrix (Fin n) (Fin k) F) : ℕ := by
  classical exact (univ.filter fun l : Line F k ↦ M.mulVec l.rep ∈ B).card

/-- **Number of projective trials, including dimension zero.**
Over a finite field with $q$ elements, there are $L=(q^k-1)/(q-1)$ projective message lines. In
particular $k=0$ has no trials; no artificial representative of the zero message is included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161; this numerical trial count is the projective refinement here. -/
theorem trials (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Nat.card (ℙ F (Fin k → F)) = (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
  rw [Projectivization.card'']; simp [Nat.card_eq_fintype_card]

/-- **Exact mean, raw second moment and variance.**
Over a finite field with $q$ elements, let $p=|B|/q^n$ and let $L$ be the number of projective
lines. For the uniform matrix, $X$ is the bad-line count, with mean $Lp$ and variance $Lp(1-p)$.
The displayed raw second moment is the variance plus the squared mean. No joint independence of
three or more image vectors is assumed or inferred.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161
and §5.1, Theorem 5.8(1), p. 136; this second-order calculation goes beyond the existence question
and the theorem's rate guarantee. -/
theorem moments (B : Finset (Fin n → F)) (k : ℕ) :
    let X := fun M : Matrix (Fin n) (Fin k) F ↦ (bad B M : ℝ)
    let L : ℝ := Nat.card (ℙ F (Fin k → F)); let p := (B.card : ℝ) / (Fintype.card F) ^ n
    univ.expect X = L * p ∧ (univ.expect fun M ↦ X M ^ 2) = L * p * (1 - p) + (L * p) ^ 2 ∧
      (univ.expect fun M ↦ (X M - L * p) ^ 2) = L * p * (1 - p) := by
  classical
  intro X L p; let I (z : W F n) : ℝ := if z ∈ B then 1 else 0
  have avg : univ.expect I = p := by simp [I, p, Fintype.expect_eq_sum_div_card]
  let Z (l : Line F k) (M : Mat F n k) := I (M.mulVec l.rep)
  have Xeq (M) : X M = ∑ l, Z l M := by simp [X, bad, Z, I, sum_boole]
  have E (l : Line F k) : univ.expect (Z l) = p := (one l.rep l.rep_ne_zero I).trans avg
  have LC : (Fintype.card (Line F k) : ℝ) = L := by simp [L, Nat.card_eq_fintype_card]
  have prodavg : (univ.expect fun z : W F n × W F n ↦ I z.1 * I z.2) = p ^ 2 := by
    rw [← avg]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, ← mul_sum, ← sum_mul,
      Fintype.card_prod, Nat.cast_mul]; ring
  have cross (l h : Line F k) : (univ.expect fun M ↦ Z l M * Z h M) =
      (if l = h then p - p ^ 2 else 0) + p ^ 2 := by
    split_ifs with heq
    · subst h; have idem M : Z l M * Z l M = Z l M := by dsimp [Z, I]; split_ifs <;> norm_num
      simp only [idem, E]; ring
    · rw [zero_add]; exact (two l h heq (fun z ↦ I z.1 * I z.2)).trans prodavg
  have first : univ.expect X = L * p := by
    simp_rw [show X = fun M ↦ ∑ l, Z l M from funext Xeq, expect_sum_comm, E]
    simp [nsmul_eq_mul, LC]
  have second : (univ.expect fun M ↦ X M ^ 2) = L * p * (1 - p) + (L * p) ^ 2 := by
    simp only [Xeq, sq, sum_mul, mul_sum, expect_sum_comm]; simp_rw [cross, sum_add_distrib]
    simp [nsmul_eq_mul, LC]; ring
  refine ⟨first, second,?_⟩
  have center M : (X M - L * p) ^ 2 = X M ^ 2 - X M * (2 * L * p) + (L * p) ^ 2 := by ring
  simp only [center, expect_add_distrib, expect_sub_distrib, ← expect_mul,
    expect_const univ_nonempty,
    first, second]; ring

/-- **Scalar-invariant output test.**
Membership in $B$ is unchanged by multiplication by a nonzero field element. This holds
for a weight ball about zero and for the singleton zero; arbitrary translated balls need
not have this property.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2),(5), pp. 160–161; this condition isolates the feature of low weight used by the projective count here. -/
@[expose] def Invariant (B : Finset (Fin n → F)) : Prop := ∀ (u : Fˣ) y, u • y ∈ B ↔ y ∈ B

/-- **Unit multiples give identical events, with full multiplicity.**
For an invariant bad set and a fixed matrix, multiplying a message by a nonzero scalar
does not change its bad-image event. Counting all nonzero bad messages gives exactly
$(q-1)X$, not $q-1$ independent draws per projective point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161; this multiplicity identity and dependence distinction are derived here for its random-map model. -/
theorem multiples [DecidableEq F] (B : Finset (Fin n → F)) (hb : Invariant B)
    (M : Matrix (Fin n) (Fin k) F) : (∀ (u : Fˣ) x, M.mulVec (u • x) ∈ B ↔ M.mulVec x ∈ B) ∧
    (univ.filter fun x ↦ x ≠ 0 ∧ M.mulVec x ∈ B).card = bad B M * (Fintype.card F - 1) := by
  classical
  have scale (u : Fˣ) (x : W F k) : M.mulVec (u • x) ∈ B ↔ M.mulVec x ∈ B := by
    rw [Units.smul_def, Matrix.mulVec_smul]; exact hb u _
  refine ⟨scale,?_⟩
  let S := univ.filter (fun l : Line F k ↦ M.mulVec l.rep ∈ B)
  have split : Function.Injective (fun a : Line F k × Fˣ ↦ a.2 • a.1.rep) := by
    rintro ⟨l, u⟩ ⟨h, v⟩ eq; have he : u • l.rep = v • h.rep := eq
    have hl : l = h := by
      rw [← l.mk_rep, ← h.mk_rep]; apply (mk_eq_mk_iff F ..).mpr; refine ⟨u⁻¹ * v,?_⟩
      rw [mul_smul, ← he, inv_smul_smul]
    subst h; exact Prod.ext rfl (Units.ext (smul_left_injective F l.rep_ne_zero he))
  have hs : bad B M = S.card := by unfold bad S; congr 1; ext; simp
  rw [hs]; rw [← Fintype.card_units, ← card_univ (α := Fˣ), ← card_product]
  symm; apply card_nbij (fun a : Line F k × Fˣ ↦ a.2 • a.1.rep)
  · rintro ⟨l, u⟩ hm; exact mem_filter.mpr ⟨mem_univ _, smul_ne_zero u.ne_zero l.rep_ne_zero,
      (scale u _).mpr (mem_filter.mp (mem_product.mp hm).1).2⟩
  · exact split.injOn
  · intro x hx; obtain ⟨nz, hB⟩ := (mem_filter.mp hx).2
    obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep F x nz
    exact ⟨(mk F x nz, u⁻¹), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu ▸ (scale u x).mpr hB⟩,
      mem_univ _⟩, by dsimp; rw [← hu, inv_smul_smul]⟩

/-- **First- and second-moment bounds on the probability of a witness.**
Let $P=\Pr[X>0]$, $a=Lp$, and $b=a^2+a(1-p)$. The union bound gives $P\le a$, while
Cauchy–Schwarz gives $a^2\le Pb$. Integrality gives $(2t+1)a\le b+t(t+1)P$ at every
integer $t\ge0$. The upper bound $LP\le(L+1)a-b$ sharpens the union bound by exploiting
$X\le L$. All are stated without division, so zero density or dimension is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161;
the exercise asks for existence. The two-sided and integer refinements for a uniformly chosen
matrix are proved here. -/
theorem risks (B : Finset (Fin n → F)) (k : ℕ) :
    let P := (univ.filter fun M : Matrix (Fin n) (Fin k) F ↦ 0 < bad B M).card /
      (Fintype.card (Matrix (Fin n) (Fin k) F) : ℝ)
    let L : ℝ := Nat.card (ℙ F (Fin k → F)); let p := (B.card : ℝ) / (Fintype.card F) ^ n
    let a := L * p; let b := a * (1 - p) + a ^ 2
    P ≤ a ∧ a ^ 2 ≤ P * b ∧ L * P ≤ (L + 1) * a - b ∧
      ∀ t : ℕ, (2 * t + 1) * a ≤ b + t * (t + 1) * P := by
  classical
  intro P L p a b; let X (M : Mat F n k) := (bad B M : ℝ)
  let I (M : Mat F n k) : ℝ := if 0 < bad B M then 1 else 0
  have EI : univ.expect I = P := by simp [I, P, Fintype.expect_eq_sum_div_card]
  obtain ⟨EX, E2, _⟩ := moments B k
  change univ.expect X = a at EX; change (univ.expect fun M ↦ X M ^ 2) = b at E2
  have cap M : X M ≤ L := by
    dsimp [X, bad, L]; rw [Nat.card_eq_fintype_card]; exact_mod_cast card_le_univ _
  have h1 M : I M ≤ X M := by dsimp [I, X]; split_ifs with h <;> exact_mod_cast (by omega)
  refine ⟨EI ▸ EX ▸ expect_le_expect (fun M _ ↦ h1 M), ?_, ?_, ?_⟩
  · have H := sum_mul_sq_le_sq_mul_sq univ I X
    have fac M : I M * X M = X M := by dsimp [I, X]; split_ifs <;> simp_all
    have sqI M : I M ^ 2 = I M := by dsimp [I]; split_ifs <;> norm_num
    rw [← EX, ← E2, ← EI]; simp only [Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm]
    rw [← sq]; exact div_le_div_of_nonneg_right (by simpa only [fac, sqI] using H) (by positivity)
  · have point M : L * I M ≤ (L + 1) * X M - X M ^ 2 := by
      by_cases h : bad B M = 0
      · simp [I, X, h]
      · have lo : 1 ≤ X M := by dsimp [X]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        simp only [I, Nat.pos_of_ne_zero h, ite_true, mul_one]
        nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr (cap M))]
    have H := expect_le_expect (s := univ) (fun M _ ↦ point M)
    simpa only [expect_sub_distrib, ← mul_expect, EI, EX, E2] using H
  · intro t; have point M : (2 * (t : ℝ) + 1) * X M ≤ X M ^ 2 + (t * (t + 1) : ℝ) * I M := by
      by_cases h : bad B M = 0
      · simp [I, X, h]
      · simp only [I, Nat.pos_of_ne_zero h, ite_true, mul_one]
        rcases le_or_gt (bad B M) t with lo | hi
        · have le : X M ≤ (t : ℝ) := by dsimp [X]; exact_mod_cast lo
          nlinarith only [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ (t : ℝ) + 1 - X M by linarith)]
        · have le : (t : ℝ) + 1 ≤ X M := by dsimp [X]; exact_mod_cast (Nat.succ_le_of_lt hi)
          nlinarith only [mul_nonneg (show 0 ≤ X M - t by linarith) (sub_nonneg.mpr le)]
    have H := expect_le_expect (s := univ) (fun M _ ↦ point M)
    simpa only [expect_add_distrib, ← mul_expect, EI, EX, E2] using H

/-- **Two-sided bounds on avoiding every bad line.**
For $L>0$ and $0<p\le1$, the first two moments bound the clean fraction between
$1-Lp+(L-1)p^2$ and $(1-p)/(1-p+Lp)$. The lower bound improves the ordinary union bound;
the upper bound uses Cauchy–Schwarz on the witness event. These are not assertions that
all individual line tests can be modeled by independent trials.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161; these two-sided finite probabilities are local refinements beyond the requested linear-code existence. -/
theorem clean_bounds (B : Finset (Fin n → F)) (k : ℕ) :
    let L : ℝ := Nat.card (ℙ F (Fin k → F)); let p := (B.card : ℝ) / (Fintype.card F) ^ n
    let D : ℝ := Fintype.card (Matrix (Fin n) (Fin k) F)
    let C := (univ.filter fun M : Matrix (Fin n) (Fin k) F ↦ bad B M = 0).card / D
    0 < L → 0 < p → 1 - L * p + (L - 1) * p ^ 2 ≤ C ∧ C ≤ (1 - p) / (1 - p + L * p) := by
  intro L p D C hL hp; obtain ⟨_, cs, upper, _⟩ := risks B k
  let P := (univ.filter fun M : Mat F n k ↦ 0 < bad B M).card / D
  have sum := card_filter_add_card_filter_not (s := univ) (fun M : Mat F n k ↦ 0 < bad B M)
  simp only [not_lt, Nat.le_zero, card_univ] at sum
  have cp : C + P = 1 := by
    dsimp [C, P]; rw [← add_div, add_comm, ← Nat.cast_add, sum]
    exact div_self (by dsimp [D]; positivity)
  change (L * p) ^ 2 ≤ P * (L * p * (1 - p) + (L * p) ^ 2) at cs
  change L * P ≤ (L + 1) * (L * p) - (L * p * (1 - p) + (L * p) ^ 2) at upper
  have h1 : p ≤ 1 := by
    dsimp [p]; rw [div_le_one (by positivity)]
    exact_mod_cast (card_le_univ B).trans_eq (by simp)
  constructor
  · apply le_of_mul_le_mul_left (a := L) _ hL
    rw [show C = 1 - P by linarith]; linarith only [upper]
  · rw [le_div_iff₀ (by linarith [mul_pos hL hp]), show C = 1 - P by linarith]
    apply le_of_mul_le_mul_left (a := L * p) _ (mul_pos hL hp); linarith only [cs]

/-- **An open integer weight ball for the random encoder.**
For a positive integer cutoff $d$, zero weight is bad and weight exactly $d$ is good.
For $d=0$ the set is empty and avoiding it does not imply injectivity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2),(5), pp. 160–161
and §5.1, Theorem 5.8(1), p. 136; this uses absolute counts rather than relative distance, with
the same strict bad-radius convention. -/
@[expose] def ball (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) :
    Finset (Fin n → F) :=
  univ.filter fun y ↦ hammingNorm y < d

private lemma ball_inv [DecidableEq F] (d : ℕ) : Invariant (ball F n d) := by
  intro u y; simp only [ball, mem_filter, mem_univ, true_and, Units.smul_def]
  rw [hammingNorm_smul (fun _ ↦ smul_right_injective F u.ne_zero)]

/-- **Zero witnesses characterize labeled minimum distance.**
Over a finite field with $q$ elements, for the open weight ball, having no bad projective line is
equivalent to separating every two distinct message labels by at least $d$ coordinates. If $d>0$
this forces the matrix to be injective, so the image code has all $q^k$ words rather than a
collapsed message set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2),(5), pp. 160–161;
the source asks to use minimum weight for a linear code. This equivalence retains the
labeled-message injectivity requirement for a random map. -/
theorem distance [DecidableEq F] (M : Matrix (Fin n) (Fin k) F) (d : ℕ) :
    (bad (ball F n d) M = 0 ↔ ∀ x y, x ≠ y → d ≤ hammingDist (M.mulVec x) (M.mulVec y)) ∧
    (0 < d → bad (ball F n d) M = 0 → Function.Injective M.mulVec) := by
  have mult := (multiples _ (ball_inv d) M).2
  have hq : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have clean : bad (ball F n d) M = 0 ↔ ∀ v ≠ 0, d ≤ hammingNorm (M.mulVec v) := by
    have E := congrArg (· = 0) mult
    simpa [ball, filter_eq_empty_iff, hq.ne', not_and] using (Iff.of_eq E).symm
  have diff (x y : W F k) : hammingDist (M.mulVec x) (M.mulVec y) =
      hammingNorm (M.mulVec (y - x)) := by
    rw [hammingDist_eq_hammingNorm, Matrix.mulVec_sub, sub_eq_neg_add]
  have equiv : bad (ball F n d) M = 0 ↔
      ∀ x y, x ≠ y → d ≤ hammingDist (M.mulVec x) (M.mulVec y) := by
    rw [clean]; constructor
    · intro h x y hxy; rw [diff]; exact h _ (sub_ne_zero.mpr hxy.symm)
    · intro h v hv; simpa [diff] using h 0 v hv.symm
  refine ⟨equiv, fun hd h x y eq ↦ ?_⟩; by_contra hn; have H := equiv.mp h x y hn
  rw [eq, hammingDist_self] at H; omega

/-- **Finite projective existence criterion and dimension obstruction.**
Over a finite field with $q$ elements, write $L=(q^k-1)/(q-1)$ and $V$ for the number of words of
weight below $d>0$. If $LV<q^n$ there is an injective generator of labeled distance at least $d$.
The familiar volume condition $q^k V\le q^n$ suffices. Conversely $k>n$ rules out every such
generator, even at distance one. This includes empty input/output coordinate types without
dividing by $n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(5), p. 161
and §5.1, Theorem 5.8(1), p. 136; the exercise asks to attain the distance–rate bound with linear
codes. Here a finite volume criterion and its sharper projective version are obtained, not an
efficient construction. -/
theorem existence [DecidableEq F] (k n d : ℕ) (hd : 0 < d) : let q := Fintype.card F
    let B := ball F n d; let L := (q ^ k - 1) / (q - 1)
    (L * B.card < q ^ n → ∃ M : Matrix (Fin n) (Fin k) F, Function.Injective M.mulVec ∧
      ∀ x y, x ≠ y → d ≤ hammingDist (M.mulVec x) (M.mulVec y)) ∧
    (q ^ k * B.card ≤ q ^ n → L * B.card < q ^ n) ∧
    (n < k → ∀ M : Matrix (Fin n) (Fin k) F, 0 < bad B M) := by
  intro q B L; have hq : 1 < q := Fintype.one_lt_card
  have pos : 0 < B.card := card_pos.mpr ⟨0, by simp [B, ball, hd]⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun hn M ↦ ?_⟩
  · obtain ⟨M, _, hM⟩ := exists_le_of_expect_le univ_nonempty (moments B k).1.le
    rw [trials] at hM; have H : (L : ℝ) * ((B.card : ℝ) / (q : ℝ) ^ n) < 1 := by
      rw [← mul_div_assoc, div_lt_one (by positivity)]; exact_mod_cast h
    have hz : bad B M = 0 := by
      have hh : (bad B M : ℝ) < 1 := hM.trans_lt H; exact Nat.lt_one_iff.mp (by exact_mod_cast hh)
    exact ⟨M, (distance M d).2 hd hz, (distance M d).1.mp hz⟩
  · have hL : L < q ^ k := (Nat.div_le_self ..).trans_lt (Nat.sub_lt (by positivity) (by decide))
    exact (Nat.mul_lt_mul_of_pos_right hL pos).trans_le h
  · by_contra! zero; have inj := (distance M d).2 hd (Nat.eq_zero_of_le_zero zero)
    have C := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fun, Fintype.card_fin] at C
    exact (Nat.pow_lt_pow_right hq hn).not_ge C

end InformationTheory.ProjectiveBadWords
