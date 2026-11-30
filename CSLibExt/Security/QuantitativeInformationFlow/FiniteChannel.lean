/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import MathlibExt.Probability.ProbabilityMassFunction.Marginal
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Cslib.Probability.PMF

/-!
# Information-theoretic channels

For a finite nonempty input alphabet and a finite output alphabet, a channel has a rectangular
real matrix of normalized nonnegative rows. We use Mathlib's `StdSimplex` for these rows and
provide a view as a family of PMFs, as used by the quantitative information flow API. Priors
are `PMF`s, in particular `PMF.uniformFintype` for the uniform prior. A prior and a channel give
a joint law with prescribed conditional probabilities only at inputs of positive prior mass.
Channels compose by multiplying their matrices.

## References

* Mário S. Alvim, Konstantinos Chatzikokolakis, Catuscia Palamidessi and Geoffrey Smith,
  [Measuring Information Leakage Using Generalized Gain Functions][alvim2012], 25th IEEE
  Computer Security Foundations Symposium (2012), pp. 265–279, §II (channels and the joint law)
  and Theorem 6.1 (the matrix-product convention for cascades).
* Barbara Espinoza and Geoffrey Smith, *Min-Entropy Leakage of Channels in Cascade*,
  Formal Aspects of Security and Trust (FAST 2011), LNCS, pp. 70–84 (2012), cited in §II of
  [alvim2012] for uniqueness of the joint law.

[alvim2012]: https://www.chatzi.org/papers/csf12_gleakage.pdf
-/

public section

open Convexity
open scoped BigOperators

namespace Cslib.Security.QuantitativeInformationFlow

/-- **Finite information-theoretic channel.** A channel from a finite nonempty secret alphabet
`X` to a finite observation alphabet `Y` consists of one normalized real probability row per
input. The rows form a rectangular matrix whose `(x, y)` entry is the probability of observing
`y` given `x`. Entries lie in `[0, 1]` and every row sums to `1`. That a channel can exist only
when `Y` is nonempty is the separate theorem `nonempty_output`. Source: [Alvim et al.][alvim2012],
§II.

[alvim2012]: https://www.chatzi.org/papers/csf12_gleakage.pdf -/
structure FiniteChannel (X Y : Type*) [Fintype X] [Nonempty X] [Fintype Y] where
  /-- The normalized probability row at each input. -/
  row : X → StdSimplex ℝ Y

namespace FiniteChannel

variable {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]

/-- **Channel matrix.** On finite alphabets with nonempty inputs, the entry `(x, y)` is the
weight of `y` in the channel's row at `x`. -/
def matrix (C : FiniteChannel X Y) : Matrix X Y ℝ :=
  Matrix.of fun x y ↦ (C.row x).weights y

/-- **Matrix entry of a channel row.** For a finite channel with nonempty input alphabet,
the matrix entry at input `x` and output `y` equals the weight of `y` in the row at `x`. -/
theorem matrix_apply (C : FiniteChannel X Y) (x : X) (y : Y) :
    C.matrix x y = (C.row x).weights y := by
  unfold matrix
  rfl

/-- **Channel extensionality.** Two channels on the same finite alphabets, with nonempty
input alphabet, are equal if their matrix entries agree at every input and output. -/
@[ext] theorem ext {C D : FiniteChannel X Y}
    (h : ∀ x y, C.matrix x y = D.matrix x y) : C = D := by
  have hrow : C.row = D.row := by
    funext x
    apply StdSimplex.ext
    apply Finsupp.ext
    intro y
    simpa only [matrix_apply] using h x y
  cases C
  cases D
  congr

/-- **The channel matrix determines the channel.** For fixed finite input and output alphabets
with nonempty inputs, the map from a channel to its matrix is injective. -/
theorem matrix_injective : Function.Injective (matrix (X := X) (Y := Y)) :=
  fun _ _ h ↦ ext fun x y ↦ congrFun (congrFun h x) y

/-- **Channel from a matrix.** A nonnegative real matrix on finite alphabets with nonempty
inputs defines a channel if every row sums to `1`. -/
noncomputable def ofMatrix (M : Matrix X Y ℝ) (hn : ∀ x y, 0 ≤ M x y)
    (hs : ∀ x, ∑ y, M x y = 1) : FiniteChannel X Y where
  row x :=
    { weights := Finsupp.equivFunOnFinite.symm (M x)
      nonneg y := hn x y
      total := (Finsupp.sum_fintype _ _ (fun _ ↦ rfl)).trans (hs x) }

/-- **Matrix construction preserves entries.** The channel constructed from a nonnegative
row-normalized matrix on finite alphabets with nonempty inputs has that same matrix. -/
@[simp] theorem matrix_ofMatrix (M : Matrix X Y ℝ) (hn : ∀ x y, 0 ≤ M x y)
    (hs : ∀ x, ∑ y, M x y = 1) : (ofMatrix M hn hs).matrix = M := by
  apply Matrix.ext
  intro x y
  simp only [matrix_apply, ofMatrix, Finsupp.coe_equivFunOnFinite_symm]

/-- **Channel entries are probabilities.** For a finite channel with nonempty input alphabet
all matrix entries lie in `[0, 1]`. -/
theorem matrix_apply_mem_Icc (C : FiniteChannel X Y) (x : X) (y : Y) :
    C.matrix x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(C.row x).weights_nonneg y, (C.row x).weights_apply_le_one y⟩

/-- **Channel rows sum to one.** For a finite channel with nonempty input alphabet the sum
of the matrix entries over all outputs is `1` at each input. -/
theorem sum_matrix_apply (C : FiniteChannel X Y) (x : X) : ∑ y, C.matrix x y = 1 :=
  (C.row x).total_of_fintype

/-- **The output alphabet is nonempty.** For a finite channel with nonempty input alphabet,
any input has a normalized row, which requires at least one output. -/
theorem nonempty_output (C : FiniteChannel X Y) : Nonempty Y :=
  (C.row (Classical.arbitrary X)).nonempty

/-- **Channel row as a PMF.** At each input of a finite channel with nonempty input alphabet,
the real entries of the row give a PMF on the finite observation alphabet. -/
noncomputable def toPMF (C : FiniteChannel X Y) (x : X) : PMF Y :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (C.matrix x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ (C.matrix_apply_mem_Icc x y).1),
      C.sum_matrix_apply, ENNReal.ofReal_one])

/-- **PMF row probabilities.** For a finite channel with nonempty input alphabet, the PMF mass
of an observation, read as a real number, equals its channel matrix entry for the given input. -/
@[simp] theorem toPMF_apply_toReal (C : FiniteChannel X Y) (x : X) (y : Y) :
    (C.toPMF x y).toReal = C.matrix x y := by
  rw [toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (C.matrix_apply_mem_Icc x y).1]

/-- **Deterministic channel.** A finite channel with nonempty input alphabet is deterministic
if every entry of its channel matrix is `0` or `1`. Source: [Alvim et al.][alvim2012], §II.

[alvim2012]: https://www.chatzi.org/papers/csf12_gleakage.pdf -/
def IsDeterministic (C : FiniteChannel X Y) : Prop :=
  ∀ x y, C.matrix x y = 0 ∨ C.matrix x y = 1

/-- **Binary entries characterize determinism.** A finite channel with nonempty input alphabet
is deterministic exactly when each entry of its matrix is `0` or `1`. -/
theorem isDeterministic_iff (C : FiniteChannel X Y) :
    C.IsDeterministic ↔ ∀ x y, C.matrix x y = 0 ∨ C.matrix x y = 1 := Iff.rfl

/-- **Determinism gives a unique output.** A finite channel with nonempty input alphabet is
deterministic exactly when, for each input, exactly one output has nonzero probability. -/
theorem isDeterministic_iff_existsUnique (C : FiniteChannel X Y) :
    C.IsDeterministic ↔ ∀ x, ∃! y, C.matrix x y ≠ 0 := by
  have hmem (x : X) (y : Y) : y ∈ (C.toPMF x).support ↔ C.matrix x y ≠ 0 := by
    simp only [← toPMF_apply_toReal, PMF.mem_support_iff, ne_eq,
      ENNReal.toReal_eq_zero_iff, PMF.apply_ne_top, or_false]
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := (C.toPMF x).support_nonempty
    have hy' := (hmem x y).mp hy
    have hs : (C.toPMF x).support = {y} := (PMF.apply_eq_one_iff _ _).mp
      ((ENNReal.toReal_eq_one_iff _).mp ((C.toPMF_apply_toReal x y).trans
        ((h x y).resolve_left hy')))
    exact ⟨y, hy', fun z hz ↦ Set.mem_singleton_iff.mp (hs ▸ (hmem x z).mpr hz)⟩
  · intro h x y
    obtain ⟨z, hz, huniq⟩ := h x
    by_cases hy : C.matrix x y = 0
    · exact Or.inl hy
    · have hs : (C.toPMF x).support = {z} := Set.eq_singleton_iff_unique_mem.mpr
        ⟨(hmem x z).mpr hz, fun w hw ↦ huniq w ((hmem x w).mp hw)⟩
      have hyz := huniq y hy
      subst z
      exact Or.inr ((C.toPMF_apply_toReal x y).symm.trans
        ((ENNReal.toReal_eq_one_iff _).mpr ((PMF.apply_eq_one_iff _ _).mpr hs)))

/-- **Prior-channel joint law.** For a finite channel with nonempty input alphabet and a prior
PMF `π` on its inputs, draw `x` from `π`, then draw `y` from the row at `x`. The resulting mass of
`(x, y)` is `π[x] C[x, y]` by `joint_apply_toReal`, so an input of zero prior mass contributes a
zero row. Source: [Alvim et al.][alvim2012], §II.

[alvim2012]: https://www.chatzi.org/papers/csf12_gleakage.pdf -/
noncomputable def joint (C : FiniteChannel X Y) (π : PMF X) : PMF (X × Y) :=
  π.bind fun x ↦ (C.toPMF x).bind fun y ↦ PMF.pure (x, y)

/-- **Joint cell mass.** For a finite channel with nonempty input alphabet and any prior PMF,
the real mass of an input-output pair is the prior input mass times the channel entry. -/
theorem joint_apply_toReal (C : FiniteChannel X Y) (π : PMF X) (x : X) (y : Y) :
    (C.joint π (x, y)).toReal = (π x).toReal * C.matrix x y := by
  rw [joint, Cslib.Probability.PMF.bind_pair_apply, ENNReal.toReal_mul, toPMF_apply_toReal]

/-- **Input marginal of the joint law.** For a finite channel with nonempty input alphabet,
the first marginal of the joint PMF constructed from any prior is that prior. -/
@[simp] theorem joint_map_fst (C : FiniteChannel X Y) (π : PMF X) :
    (C.joint π).map Prod.fst = π := by
  apply PMF.ext
  intro x
  rw [PMF.map_fst_apply, joint]
  simp_rw [Cslib.Probability.PMF.bind_pair_apply]
  have hsum : ∑ y, C.toPMF x y = 1 := by
    simpa only [tsum_fintype] using (C.toPMF x).tsum_coe
  rw [← Finset.mul_sum, hsum, mul_one]

/-- **Uniqueness of the prior-channel joint law.** For a finite channel with nonempty input
alphabet, a joint PMF is the one induced by the prior and channel exactly if its input marginal
is the prior and the ratio of joint mass to input mass equals the channel entry at every input
with positive prior mass. There is no conditional constraint at a zero-mass input. (Any joint
PMF with this input marginal has a zero row at such an input, because that row sums to the zero
input mass; this theorem does not state that fact separately.) Source: [Alvim et al.][alvim2012],
§II.

[alvim2012]: https://www.chatzi.org/papers/csf12_gleakage.pdf -/
theorem eq_joint_iff (C : FiniteChannel X Y) (π : PMF X) (q : PMF (X × Y)) :
    q = C.joint π ↔ q.map Prod.fst = π ∧
      ∀ x, 0 < (π x).toReal → ∀ y, (q (x, y)).toReal / (π x).toReal = C.matrix x y := by
  constructor
  · rintro rfl
    refine ⟨C.joint_map_fst π, fun x hx y ↦ ?_⟩
    rw [joint_apply_toReal, mul_comm, mul_div_cancel_right₀ _ hx.ne']
  · rintro ⟨hm, hc⟩
    apply PMF.ext
    rintro ⟨x, y⟩
    apply (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top _) ((C.joint π).apply_ne_top _)).mp
    rw [joint_apply_toReal]
    by_cases hx : 0 < (π x).toReal
    · rw [mul_comm]
      exact (div_eq_iff hx.ne').mp (hc x hx y)
    · have hπ : (π x).toReal = 0 := le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
      have hq : ∑ z, (q (x, z)).toReal = 0 := by
        rw [← PMF.toReal_map_fst_apply, hm, hπ]
      rw [hπ, zero_mul]
      exact le_antisymm (hq ▸ Finset.single_le_sum
        (f := fun z ↦ (q (x, z)).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_univ y)) ENNReal.toReal_nonneg

variable [Nonempty Y]

/-- **Cascade of finite channels.** For finite alphabets `X`, `Y`, and `Z`, with `X` and `Y`
nonempty, first use `C : X → Y` and then `D : Y → Z`. Their cascade is the channel from `X` to
`Z` with matrix `C.matrix * D.matrix`. Source: [Alvim et al.][alvim2012], Theorem 6.1.

[alvim2012]: https://www.chatzi.org/papers/csf12_gleakage.pdf -/
noncomputable def cascade (C : FiniteChannel X Y) (D : FiniteChannel Y Z) : FiniteChannel X Z :=
  ofMatrix (C.matrix * D.matrix)
    (fun x z ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun y _ ↦
        mul_nonneg (C.matrix_apply_mem_Icc x y).1 (D.matrix_apply_mem_Icc y z).1)
    (fun x ↦ by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, D.sum_matrix_apply, mul_one]
      exact C.sum_matrix_apply x)

/-- **Matrix of a cascade.** The matrix of two composable finite channels in cascade is the
product of their matrices, with the first channel's matrix on the left. The first and intermediate
alphabets are nonempty. -/
@[simp] theorem matrix_cascade (C : FiniteChannel X Y) (D : FiniteChannel Y Z) :
    (C.cascade D).matrix = C.matrix * D.matrix := by
  rw [cascade, matrix_ofMatrix]

end FiniteChannel
end Cslib.Security.QuantitativeInformationFlow
