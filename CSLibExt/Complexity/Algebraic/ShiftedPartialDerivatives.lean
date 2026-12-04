/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The dimension of shifted partial derivatives

The measure uses ordinary partial differentiation over an arbitrary field and shifts by
monomials of exactly the specified degree. We prove subadditivity and the dimension bound
from the homogeneous subspace containing all the shifted derivatives.

## References

* Neeraj Kayal, *An exponential lower bound for the sum of powers of bounded degree
  polynomials*, Electronic Colloquium on Computational Complexity, Report TR12-081 (2012),
  Definition 3 (Definition 5 in §3 of Revision 1),
  <https://eccc.weizmann.ac.il/report/2012/081/>, introduces the measure with derivatives of
  order at most `k` and shifts of degree at most `ℓ`.
* Ankit Gupta, Pritish Kamath, Neeraj Kayal, and Ramprasad Saptharishi,
  *Approaching the Chasm at Depth Four*, Journal of the ACM 61 (2014), 1–16,
  [doi:10.1145/2629541](https://doi.org/10.1145/2629541). See the notation and
  subadditivity argument in §§3–4 of the [authors' manuscript](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/lowerbound-1.pdf),
  which use shifts of degree at most `ℓ`.
* Ramprasad Saptharishi, *A survey of lower bounds in arithmetic circuit complexity*,
  [version 9.0.3](https://github.com/dasarpmar/lowerbounds-survey/blob/af95c539791b6ec0c3f86a135a98a3e0aca34613/chap_d4botfanin.tex#L38-L73),
  “Building the complexity measure”; the rank diagram singles out the exact-degree
  variant and its homogeneous degree `ℓ + d - k`.
-/

@[expose] public section

namespace Cslib.Complexity.Algebraic

open MvPolynomial

variable {F : Type*} [Field F] {n : ℕ}

local instance : LeftCommutative (fun (i : Fin n) (p : MvPolynomial (Fin n) F) => pderiv i p) :=
  ⟨pderiv_comm⟩

/-- **Shifted partial derivative.** For a polynomial `f` in `n` variables, this is the family
indexed by `{a : Fin n →₀ ℕ // a.degree = ℓ} × Sym (Fin n) k`: the pairs `(a, α)` of an exponent
`a` with `a.degree = ℓ`, so that the monomial `x^a` has degree exactly `ℓ`, and a multiset `α`
of exactly `k` variables. Its member at `(a, α)` is `x^a * ∂^α f`: the ordinary formal partial
derivatives `pderiv i` of `f` along the variables `i` of `α`, taken with multiplicity (their
order does not matter), times the monic monomial `x^a = monomial a 1`. -/
noncomputable def shiftedPartial (f : MvPolynomial (Fin n) F) {k ℓ : ℕ}
    (p : {a : Fin n →₀ ℕ // a.degree = ℓ} × Sym (Fin n) k) : MvPolynomial (Fin n) F :=
  monomial p.1.val 1 * (p.2 : Multiset (Fin n)).foldr (fun i f => pderiv i f) f

/-- **Dimension of shifted partial derivatives.** Over any field `F`, for a polynomial `f`
in `n` variables, this is the dimension over `F` of the span of `m * ∂^α f` over every monic
monomial `m` of degree exactly `ℓ` and every derivative multi-index `α` of order exactly `k`.
The partials are ordinary formal partials (not Hasse derivatives), including in positive
characteristic, and order zero leaves `f` unchanged. An empty generator family spans zero.
Kayal (2012, ECCC TR12-081) introduces the measure with derivatives of order at most `k` and
shifts of degree at most `ℓ`.
See the rank diagram in Saptharishi's survey, “Building the complexity measure”, for the
exact-degree variant of the shifted partials of Gupta, Kamath, Kayal, and Saptharishi. -/
noncomputable def shiftedPartialsDim (k ℓ : ℕ) (f : MvPolynomial (Fin n) F) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range (shiftedPartial (k := k) (ℓ := ℓ) f)))

private theorem shiftedPartialsSpan_finite (k ℓ : ℕ) (f : MvPolynomial (Fin n) F) :
    Module.Finite F (Submodule.span F (Set.range (shiftedPartial (k := k) (ℓ := ℓ) f))) := by
  have : Finite {a : Fin n →₀ ℕ // a.degree = ℓ} := (Finsupp.finite_of_degree_eq ℓ).to_subtype
  exact Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))

private theorem range_shiftedPartial (k ℓ : ℕ) (f : MvPolynomial (Fin n) F) :
    Set.range (shiftedPartial (k := k) (ℓ := ℓ) f) =
      {p | ∃ (a : Fin n →₀ ℕ) (l : List (Fin n)), a.degree = ℓ ∧ l.length = k ∧
        monomial a 1 * l.foldr (fun i q => pderiv i q) f = p} := by
  ext p
  constructor
  · rintro ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩
    obtain ⟨l, rfl⟩ := Quotient.exists_rep s
    exact ⟨a, l, a.property, hs, (congrArg _ (Multiset.coe_foldr _ _ _)).symm⟩
  · rintro ⟨a, l, ha, hl, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨l, hl⟩), congrArg _ (Multiset.coe_foldr _ _ _)⟩

-- List presentation of the same generators, used by the proofs and the tests: apply exactly `k`
-- ordinary partial derivatives at the positions in a list of variables, then multiply by a
-- monic monomial of degree exactly `ℓ`.
theorem shiftedPartialsDim_eq_finrank_span_lists (k ℓ : ℕ) (f : MvPolynomial (Fin n) F) :
    shiftedPartialsDim k ℓ f = Module.finrank F (Submodule.span F
      {p | ∃ (a : Fin n →₀ ℕ) (l : List (Fin n)), a.degree = ℓ ∧ l.length = k ∧
        monomial a 1 * l.foldr (fun i q => pderiv i q) f = p}) := by
  rw [shiftedPartialsDim, range_shiftedPartial]

private theorem foldr_pderiv_add (l : List (Fin n)) (f g : MvPolynomial (Fin n) F) :
    l.foldr (fun i q => pderiv i q) (f + g) =
      l.foldr (fun i q => pderiv i q) f + l.foldr (fun i q => pderiv i q) g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, ih, map_add]

/-- **Subadditivity of shifted-partials dimension.** For fixed derivative order `k` and shift
 degree `ℓ`, the measure of the sum of two polynomials over the same field and variables is at
most the sum of their measures. -/
theorem shiftedPartialsDim_add_le (k ℓ : ℕ) (f g : MvPolynomial (Fin n) F) :
    shiftedPartialsDim k ℓ (f + g) ≤ shiftedPartialsDim k ℓ f + shiftedPartialsDim k ℓ g := by
  let U := Submodule.span F (Set.range (shiftedPartial (k := k) (ℓ := ℓ) f))
  let V := Submodule.span F (Set.range (shiftedPartial (k := k) (ℓ := ℓ) g))
  have : Module.Finite F U := shiftedPartialsSpan_finite k ℓ f
  have : Module.Finite F V := shiftedPartialsSpan_finite k ℓ g
  suffices h : Submodule.span F (Set.range (shiftedPartial (k := k) (ℓ := ℓ) (f + g))) ≤ U ⊔ V by
    exact (Submodule.finrank_mono h).trans (by
      change Module.finrank F (U ⊔ V : Submodule F (MvPolynomial (Fin n) F)) ≤
        Module.finrank F U + Module.finrank F V
      rw [← Submodule.finrank_sup_add_finrank_inf_eq U V]
      exact Nat.le_add_right _ _)
  rw [range_shiftedPartial]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, l, ha, hl, rfl⟩
  rw [foldr_pderiv_add, mul_add]
  refine Submodule.mem_sup.mpr ⟨_, ?_, _, ?_, rfl⟩
  · apply Submodule.subset_span
    rw [range_shiftedPartial]
    exact ⟨a, l, ha, hl, rfl⟩
  · apply Submodule.subset_span
    rw [range_shiftedPartial]
    exact ⟨a, l, ha, hl, rfl⟩

private theorem isHomogeneous_foldr_pderiv {f : MvPolynomial (Fin n) F} {d : ℕ}
    (hf : f.IsHomogeneous d) (l : List (Fin n)) :
    (l.foldr (fun i q => pderiv i q) f).IsHomogeneous (d - l.length) := by
  induction l with
  | nil => simpa using hf
  | cons i l ih => simpa [Nat.sub_sub, List.foldr_cons] using ih.pderiv (i := i)

private theorem foldr_pderiv_eq_zero_of_lt {f : MvPolynomial (Fin n) F} {d : ℕ}
    (hf : f.IsHomogeneous d) {l : List (Fin n)} (hl : d < l.length) :
    l.foldr (fun i q => pderiv i q) f = 0 := by
  induction l with
  | nil => simp at hl
  | cons i l ih =>
    by_cases hd : d < l.length
    · simp [List.foldr_cons, ih hd]
    · have he : d - l.length = 0 := by simp only [List.length_cons] at hl; omega
      have hh := isHomogeneous_foldr_pderiv hf l
      rw [he] at hh
      have hz := Nat.eq_zero_of_le_zero hh.totalDegree_le
      rw [List.foldr_cons, totalDegree_eq_zero_iff_eq_C.mp hz, pderiv_C]

/-- **Derivatives above the homogeneous degree vanish.** If `f` is homogeneous of degree `d`
and `d < k`, its shifted-partials dimension is zero for every shift degree `ℓ`. -/
theorem shiftedPartialsDim_eq_zero_of_degree_lt {f : MvPolynomial (Fin n) F} {d k : ℕ}
    (hf : f.IsHomogeneous d) (hk : d < k) (ℓ : ℕ) : shiftedPartialsDim k ℓ f = 0 := by
  rw [shiftedPartialsDim_eq_finrank_span_lists]
  rw [show Submodule.span F _ = (⊥ : Submodule F (MvPolynomial (Fin n) F)) from by
    apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨a, l, _, hl, rfl⟩
    rw [foldr_pderiv_eq_zero_of_lt hf (hl ▸ hk), mul_zero]
    exact Submodule.zero_mem _]
  exact finrank_bot _ _

private theorem finrank_homogeneousSubmodule (t : ℕ) :
    Module.finrank F (homogeneousSubmodule (Fin n) F t) = (n + t - 1).choose t := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let s : Set (Fin n →₀ ℕ) := {a | a.degree = t}
  have : Finite s := (Finsupp.finite_of_degree_eq t).to_subtype
  let _ : Fintype s := Fintype.ofFinite s
  let e : Sym (Fin n) t ≃ s := Sym.equivNatSum _ t
  let e' := AddMonoidAlgebra.supportedEquivFinsupp (R := F) (S := F) s
  change Module.finrank F (AddMonoidAlgebra.supported F F s) = _
  rw [e'.finrank_eq, Module.finrank_finsupp_self, ← Fintype.card_congr e]
  simpa using Sym.card_sym_eq_choose (α := Fin n) t

/-- **Homogeneous upper bound for shifted partials.** If `f` is homogeneous of degree `d`,
its shifted-partials dimension for order `k` and shift degree `ℓ` is at most
`(n + ℓ + d - k - 1).choose (n - 1)`, with subtraction in `ℕ`. For `0 < n` and `k ≤ d` this
counts the monomials of degree `d - k + ℓ`; for `k > d` the dimension is zero. With no variables
(`n = 0`) the stated bound is one. -/
theorem shiftedPartialsDim_le_choose {f : MvPolynomial (Fin n) F} {d : ℕ}
    (hf : f.IsHomogeneous d) (k ℓ : ℕ) :
    shiftedPartialsDim k ℓ f ≤ (n + ℓ + d - k - 1).choose (n - 1) := by
  obtain hk | hk := le_or_gt k d
  · let t := ℓ + (d - k)
    have : Module.Finite F (homogeneousSubmodule (Fin n) F t) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
    have hle : Submodule.span F (Set.range (shiftedPartial (k := k) (ℓ := ℓ) f)) ≤
        homogeneousSubmodule (Fin n) F t := by
      rw [range_shiftedPartial]
      apply Submodule.span_le.mpr
      rintro _ ⟨a, l, ha, hl, rfl⟩
      refine (mem_homogeneousSubmodule _ _).2 ?_
      have hh := isHomogeneous_foldr_pderiv hf l
      rw [hl] at hh
      exact (isHomogeneous_monomial 1 ha).mul hh
    refine (Submodule.finrank_mono hle).trans ?_
    rw [finrank_homogeneousSubmodule]
    cases n with
    | zero =>
      simp only [Nat.zero_add, Nat.zero_sub, Nat.choose_zero_right]
      cases t with
      | zero => decide
      | succ t => simp
    | succ n =>
      have h₁ : n.succ + t - 1 - t = n := by omega
      have h₂ : n.succ + t - 1 = n.succ + ℓ + d - k - 1 := by dsimp [t]; omega
      rw [← Nat.choose_symm (by omega : t ≤ n.succ + t - 1), h₁, h₂, Nat.succ_sub_one]
  · rw [shiftedPartialsDim_eq_zero_of_degree_lt hf hk]
    exact Nat.zero_le _

end Cslib.Complexity.Algebraic
