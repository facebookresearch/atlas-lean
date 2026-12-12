/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Sketching.MinHash
public import MathlibExt.Probability.Distributions.BinomialEventCount
public import MathlibExt.Probability.Distributions.BinomialMoments

/-!
# Min-hash signature agreement is binomial in the Jaccard coefficient

A min-hash read mapper (Quedenfeld and Rahmann) summarizes a set `Q` of `q`-grams by its
*signature* `(h_{π 0}(Q), …, h_{π (s - 1)}(Q))` under `s` permutations `π 0, …, π (s - 1)` of the
universe, where the *min-hash* `h_π(Q)` of a nonempty set `Q` is the element of `Q` that comes
first in the order `π`, that is, the element of `Q` with the least image under `π`. Two sets are
compared by the number `K` of coordinates on which their signatures agree.

Here the universe is any finite linearly ordered type `U`; the `q`-grams `Σ^q` over
`Σ = {A, C, G, T}`, ordered lexicographically, are one. The sets `Q` and `Q'` are nonempty
`Finset`s of `U`, with Jaccard coefficient `J = |Q ∩ Q'| / |Q ∪ Q'|`. The permutations
`π 0, …, π (s - 1)` are random variables on a probability space `(Ω, P)`: mutually independent
(`ProbabilityTheory.iIndepFun`), each with the uniform law `ProbabilityTheory.uniformOn Set.univ`
on `Equiv.Perm U`, for a measurable structure on `Equiv.Perm U` in which singletons are
measurable.

## Main results

* `hasLaw_signatureAgreements_binomial`: **`K` has the binomial law `Bin(s, J)`, and for
  `s ≥ 1` the estimator `K / s` has mean `J` and variance `J (1 - J) / s`.**

The proof: a permutation is injective, so the min-hashes of `Q` and `Q'` under `π` agree exactly
when the minima `min π(Q)` and `min π(Q')` do, which has probability `J` for a uniformly random
`π` (`uniformOn_minHash_collision`). The agreement events of the `s` coordinates are independent
because the permutations are, so `K` counts independent events of probability `J` and is binomial
(`ProbabilityTheory.iIndepSet.hasLaw_ncard_binomial`); its mean and variance are those of the
binomial law.

## References

* J. Quedenfeld and S. Rahmann, *Variant tolerant read mapping using min-hashing*,
  arXiv:1702.01703 (2017), §2.1.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Sketching.MinHash

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

variable {U : Type*} [LinearOrder U]

-- The min-hash `h_π(Q)` of a nonempty set `Q`: the element of `Q` that comes first in the order
-- `π`, the one whose image under `π` is least (`minHashElem_eq_iff`).
def minHashElem (π : Equiv.Perm U) (Q : Finset U) (hQ : Q.Nonempty) : U :=
  π.symm ((Q.image π).min' (hQ.image π))

theorem minHashElem_mem (π : Equiv.Perm U) {Q : Finset U} (hQ : Q.Nonempty) :
    minHashElem π Q hQ ∈ Q := by
  obtain ⟨x, hx, hxm⟩ := mem_image.mp ((Q.image π).min'_mem (hQ.image π))
  rwa [minHashElem, ← hxm, Equiv.symm_apply_apply]

theorem apply_minHashElem_le (π : Equiv.Perm U) {Q : Finset U} (hQ : Q.Nonempty) {x : U}
    (hx : x ∈ Q) : π (minHashElem π Q hQ) ≤ π x := by
  rw [minHashElem, Equiv.apply_symm_apply]
  exact (Q.image π).min'_le _ (mem_image_of_mem π hx)

-- `h_π(Q)` is the one element of `Q` whose image under `π` is at most that of every element of
-- `Q`.
theorem minHashElem_eq_iff (π : Equiv.Perm U) {Q : Finset U} (hQ : Q.Nonempty) (z : U) :
    minHashElem π Q hQ = z ↔ z ∈ Q ∧ ∀ x ∈ Q, π z ≤ π x := by
  constructor
  · rintro rfl
    exact ⟨minHashElem_mem π hQ, fun x hx => apply_minHashElem_le π hQ hx⟩
  · rintro ⟨hz, hmin⟩
    exact π.injective
      (le_antisymm (apply_minHashElem_le π hQ hz) (hmin _ (minHashElem_mem π hQ)))

-- The min-hashes of `Q` and `Q'` agree exactly when the minima `minHash π Q = min π(Q)` and
-- `minHash π Q'` do, as `π` is injective.
theorem minHashElem_eq_minHashElem_iff (π : Equiv.Perm U) {Q Q' : Finset U} (hQ : Q.Nonempty)
    (hQ' : Q'.Nonempty) :
    minHashElem π Q hQ = minHashElem π Q' hQ' ↔ minHash π Q = minHash π Q' := by
  rw [minHash, minHash, ← Finset.coe_min' (hQ.image π), ← Finset.coe_min' (hQ'.image π),
    WithTop.coe_inj, minHashElem, minHashElem, π.symm.injective.eq_iff]

variable {s : ℕ}

-- The min-hash signature `(h_{π 0}(Q), …, h_{π (s - 1)}(Q))` of a nonempty set `Q`.
def minHashSignature (π : Fin s → Equiv.Perm U) (Q : Finset U) (hQ : Q.Nonempty) : Fin s → U :=
  fun r => minHashElem (π r) Q hQ

-- The number of coordinates on which the min-hash signatures of `Q` and `Q'` agree.
def signatureAgreements (π : Fin s → Equiv.Perm U) {Q Q' : Finset U} (hQ : Q.Nonempty)
    (hQ' : Q'.Nonempty) : ℕ :=
  #{r | minHashSignature π Q hQ r = minHashSignature π Q' hQ' r}

theorem signatureAgreements_eq_ncard (π : Fin s → Equiv.Perm U) {Q Q' : Finset U}
    (hQ : Q.Nonempty) (hQ' : Q'.Nonempty) :
    signatureAgreements π hQ hQ' =
      {r | minHashElem (π r) Q hQ = minHashElem (π r) Q' hQ'}.ncard := by
  rw [signatureAgreements, ← Set.ncard_coe_finset, coe_filter_univ]
  rfl

/-- **Min-hash signature agreement is binomial in the Jaccard coefficient.** Let $U$ be a finite
linearly ordered type, for instance the set $\Sigma^q$ of $q$-grams over
$\Sigma = \{A, C, G, T\}$ ordered lexicographically. Let $Q, Q' \subseteq U$ be nonempty and let
$J = |Q \cap Q'| / |Q \cup Q'|$ be their Jaccard coefficient. Let $\pi_0, \dots, \pi_{s-1}$ be
independent random permutations of $U$ on a probability space $(\Omega, P)$, each uniformly
distributed on the permutations of $U$ (`ProbabilityTheory.uniformOn Set.univ`, for any measurable
structure on the permutations in which singletons are measurable). For a permutation $\sigma$ let
the min-hash $h_\sigma(Q)$ be the element of $Q$ that comes first in the order $\sigma$, the one
with the least image under $\sigma$. Then the number
$K = \#\{r < s : h_{\pi_r}(Q) = h_{\pi_r}(Q')\}$ of coordinates on which the signatures
$(h_{\pi_r}(Q))_{r < s}$ and $(h_{\pi_r}(Q'))_{r < s}$ agree has the binomial law
$\mathrm{Bin}(s, J)$, and for $s \ge 1$ the estimator $K / s$ has mean $J$ and variance
$J (1 - J) / s$.

Source: J. Quedenfeld and S. Rahmann, *Variant tolerant read mapping using min-hashing*,
arXiv:1702.01703 (2017), §2.1 (Lemma 1, the min-hash property, and the signature length $s$). -/
theorem hasLaw_signatureAgreements_binomial [Finite U] [DecidableEq U]
    [MeasurableSpace (Equiv.Perm U)] [MeasurableSingletonClass (Equiv.Perm U)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π : Fin s → Ω → Equiv.Perm U} (hindep : iIndepFun π P)
    (hunif : ∀ r, HasLaw (π r) (uniformOn Set.univ) P)
    {Q Q' : Finset U} (hQ : Q.Nonempty) (hQ' : Q'.Nonempty)
    {J : I} (hJ : (J : ℝ) = ((Q ∩ Q').card : ℝ) / (Q ∪ Q').card) :
    HasLaw (fun ω => signatureAgreements (fun r => π r ω) hQ hQ') (binomial s J) P ∧
      (0 < s →
        ∫ ω, (signatureAgreements (fun r => π r ω) hQ hQ' : ℝ) / s ∂P = (J : ℝ) ∧
        Var[fun ω => (signatureAgreements (fun r => π r ω) hQ hQ' : ℝ) / s; P] =
          (J : ℝ) * (1 - (J : ℝ)) / s) := by
  -- The agreement event of one coordinate, as a set of permutations, has probability `J`. (The
  -- statement's `Q ∩ Q'` and `Q ∪ Q'` use the caller's decidable equality, which need not be the
  -- linear order's: on `Lex (Fin q → Fin 4)` the linear order is classical.)
  set C : Set (Equiv.Perm U) := {τ | minHashElem τ Q hQ = minHashElem τ Q' hQ'} with hC_def
  have hC : MeasurableSet C := C.toFinite.measurableSet
  have hCJ : (uniformOn (Set.univ : Set (Equiv.Perm U))).real C = J := by
    have hset : C = {τ : Equiv.Perm U | minHash τ Q = minHash τ Q'} :=
      Set.ext fun τ => minHashElem_eq_minHashElem_iff τ hQ hQ'
    have hcoll := uniformOn_minHash_collision Q Q'
      (by convert hQ.mono (subset_union_left : Q ⊆ Q ∪ Q'))
    rw [measureReal_def, hset, hcoll, hJ, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    congr <;> exact Subsingleton.elim _ _
  -- Measurable versions of the permutations, almost surely equal to them.
  set π' : Fin s → Ω → Equiv.Perm U := fun r => (hunif r).aemeasurable.mk (π r)
  have hπ'm : ∀ r, Measurable (π' r) := fun r => (hunif r).aemeasurable.measurable_mk
  have hππ' : ∀ r, π r =ᵐ[P] π' r := fun r => (hunif r).aemeasurable.ae_eq_mk
  have hindep' : iIndepFun π' P := hindep.congr hππ'
  -- The agreement events of the coordinates are independent, each of probability `J`.
  set E : Fin s → Set Ω := fun r => π' r ⁻¹' C with hE_def
  have hE : ∀ r, MeasurableSet (E r) := fun r => hπ'm r hC
  have hIndE : iIndepSet E P :=
    (iIndepSet_iff_meas_biInter hE).2 fun S =>
      hindep'.measure_inter_preimage_eq_mul S fun _ _ => hC
  have hPE : ∀ r, P.real (E r) = J := fun r => by
    rw [← hCJ]
    exact ((hunif r).congr (hππ' r).symm).measureReal_eq (p := (· ∈ C)) hC
  -- So the number of agreeing coordinates is binomial.
  have hlaw : HasLaw (fun ω => signatureAgreements (fun r => π r ω) hQ hQ') (binomial s J) P := by
    refine (hIndE.hasLaw_ncard_binomial hE hPE).congr ?_
    filter_upwards [ae_all_iff.2 hππ'] with ω hω
    rw [signatureAgreements_eq_ncard]
    simp only [hω, hE_def, hC_def, Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨hlaw, fun hs => ?_⟩
  -- Its mean and variance are those of the binomial law.
  have hlawR : HasLaw (fun ω => (signatureAgreements (fun r => π r ω) hQ hQ' : ℝ))
      Bin(ℝ, s, J) P :=
    (hasLaw_map (measurable_from_nat (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp hlaw
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  constructor
  · rw [integral_div, integral_of_hasLaw_binomial hlawR]
    field_simp
  · simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, variance_of_hasLaw_binomial hlawR]
    field_simp

end Cslib.Bioinformatics.Sketching.MinHash
