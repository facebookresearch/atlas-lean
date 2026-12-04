/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.IdentDistribIndep

/-!
# Reflected random walks

Starting at `W₀ = 0`, the Lindley recursion updates by `W_{k+1} = max 0 (W_k + Z_k)`.
With independent increments of the same law, reversing the increments preserves their joint
law. The recursion value `W_n` therefore has the same distribution as the maximum of the
forward partial sums, including the initial sum of zero.

See O. Boxma, O. Kella and M. Mandjes, *On fluctuation-theoretic decompositions via Lindley-type
recursions*, Stochastic Processes and their Applications 165 (2023), 316–336,
DOI: 10.1016/j.spa.2023.09.004, §3, equations (15)–(16) and Remark 4. Durno et al.,
*Expanding the boundaries of local similarity analysis*, BMC Genomics 14 (Suppl 1), S3 (2013),
DOI: 10.1186/1471-2164-14-S1-S3, Lemma 2, use the identity in local similarity analysis;
the common-law hypothesis needed for reversal is explicit here.

The deterministic recurrences come from the `SingleSequence` module in
`CSLibExt/Bioinformatics/Alignment/ScoreSignificance`. The existing declarations there retain
the documentation and Blueprint credit for that part.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory.ReflectedWalk

-- The deterministic implementation shared with SingleSequence. The folds take `Max` directly
-- so execution needs only maximum, addition, and zero, not a bundled order instance. The
-- prefix-maximum interpretation is proved below for linearly ordered, monotone addition.
def endpoint {R : Type*} [Zero R] [Add R] [Max R] (zs : List R) : R :=
  zs.foldl (fun q z => max 0 (q + z)) 0

@[simp] theorem endpoint_nil {R : Type*} [Zero R] [Add R] [Max R] :
    endpoint ([] : List R) = 0 := rfl

def prefixMax {R : Type*} [Zero R] [Add R] [Max R] (zs : List R) : R :=
  zs.foldr (fun z q => max 0 (z + q)) 0

@[simp] theorem prefixMax_nil {R : Type*} [Zero R] [Add R] [Max R] :
    prefixMax ([] : List R) = 0 := rfl

@[simp] theorem prefixMax_cons {R : Type*} [Zero R] [Add R] [Max R] (z : R) (zs : List R) :
    prefixMax (z :: zs) = max 0 (z + prefixMax zs) := rfl

section Ordered

variable {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

theorem sum_le_prefixMax_of_prefix {s zs : List R} (h : s <+: zs) : s.sum ≤ prefixMax zs := by
  induction zs generalizing s with
  | nil => rw [List.prefix_nil.1 h]; rfl
  | cons z zs ih =>
    rcases List.prefix_cons_iff.1 h with rfl | ⟨t, rfl, ht⟩
    · exact le_max_left _ _
    · rw [List.sum_cons, prefixMax_cons]
      exact (add_le_add_right (ih ht) z).trans (le_max_right _ _)

end Ordered

theorem exists_prefix_sum_eq_prefixMax {R : Type*} [Zero R] [Add R] [LinearOrder R]
    (zs : List R) : ∃ s, s <+: zs ∧ s.sum = prefixMax zs := by
  induction zs with
  | nil => exact ⟨[], List.prefix_rfl, rfl⟩
  | cons z zs ih =>
    obtain ⟨s, hs, heq⟩ := ih
    rcases le_total 0 (z + prefixMax zs) with h | h
    · exact ⟨z :: s, List.prefix_cons_iff.2 (Or.inr ⟨s, rfl, hs⟩), by
        rw [List.sum_cons, heq, prefixMax_cons, max_eq_right h]⟩
    · exact ⟨[], List.nil_prefix, by rw [prefixMax_cons, max_eq_left h]; rfl⟩

theorem endpoint_eq_prefixMax_reverse {R : Type*} [AddCommMonoid R] [Max R] (zs : List R) :
    endpoint zs = prefixMax zs.reverse := by
  rw [prefixMax, List.foldr_reverse]
  simp only [endpoint, add_comm]

theorem endpoint_concat {R : Type*} [Zero R] [Add R] [Max R] (zs : List R) (z : R) :
    endpoint (zs ++ [z]) = max 0 (endpoint zs + z) := by
  simp [endpoint, List.foldl_append]

private theorem reverse_ofFn_eq_ofFn_rev {α : Type*} {n : ℕ} (z : Fin n → α) :
    (List.ofFn z).reverse = List.ofFn (fun i => z i.rev) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_reverse, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev, List.length_ofFn]
  omega

private theorem measurable_endpoint_ofFn (n : ℕ) :
    Measurable (fun z : Fin n → ℝ => endpoint (List.ofFn z)) := by
  induction n with
  | zero => simp [endpoint]
  | succ n ih =>
    have hrestr : Measurable (fun z : Fin (n + 1) → ℝ => fun i : Fin n => z i.castSucc) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    simpa only [List.ofFn_succ_last, endpoint_concat, Function.comp_def, Pi.add_apply] using
      measurable_const.max ((ih.comp hrestr).add (measurable_pi_apply (Fin.last n)))

/-- Let `Z₀, …, Z_{n-1}` be independent, identically distributed real increments. Start the
reflected walk at `W₀ = 0` and set `W_{k+1} = max 0 (W_k + Z_k)`. Then `W_n` has the same
distribution as `max_{0 ≤ k ≤ n} S_k`, where `S_k` is the sum of the first `k` increments.
The empty sum `S₀ = 0` is included, so the statement also covers `n = 0`.

See Boxma, Kella and Mandjes (2023), §3, equations (15)–(16) and Remark 4,
DOI: 10.1016/j.spa.2023.09.004. -/
theorem identDistrib_endpoint_prefixMax {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (Z : Fin n → Ω → ℝ)
    (hIndep : iIndepFun Z μ) (hLaw : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    IdentDistrib (fun ω => endpoint (List.ofFn (fun i => Z i ω)))
      (fun ω => prefixMax (List.ofFn (fun i => Z i ω))) μ μ := by
  have hrev : iIndepFun (fun i : Fin n => Z i.rev) μ := hIndep.precomp Fin.rev_injective
  have htuple : IdentDistrib (fun ω i => Z i ω) (fun ω (i : Fin n) => Z i.rev ω) μ μ :=
    IdentDistrib.pi (fun i => hLaw i i.rev) hIndep hrev
  have h := htuple.comp (measurable_endpoint_ofFn n)
  have hpoint (ω : Ω) : endpoint (List.ofFn (fun i : Fin n => Z i.rev ω)) =
      prefixMax (List.ofFn (fun i => Z i ω)) := by
    rw [← reverse_ofFn_eq_ofFn_rev (fun i : Fin n => Z i ω),
      endpoint_eq_prefixMax_reverse, List.reverse_reverse]
  simpa only [Function.comp_def, hpoint] using h

end ProbabilityTheory.ReflectedWalk
