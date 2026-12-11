/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic

/-!
# Principal parts at the finite primes

A local class can first be represented by a global fraction, by density. Separating the
power of the chosen prime in its denominator from the coprime factor produces a fraction
that is integral at every other prime.

## References

* Brian Conrad, Math 248A, *A lattice in the adele ring*, Theorem 2.0.1, p. 2,
  <https://math.stanford.edu/~conrad/248APage/handouts/adelelattice.pdf>.
-/

namespace MathlibExt.NumberTheory

open IsDedekindDomain HeightOneSpectrum Ideal
open scoped nonZeroDivisors

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

private abbrev locals (v : HeightOneSpectrum R) :=
  (v.adicCompletion K) ⧸ (v.adicCompletionIntegers K).toAddSubgroup

private noncomputable def part (v : HeightOneSpectrum R) : K →+ locals (K := K) v :=
  (QuotientAddGroup.mk' _).comp (algebraMap K (v.adicCompletion K)).toAddMonoidHom

private lemma part_zero (v : HeightOneSpectrum R) (x : K) :
    part v x = 0 ↔ v.valuation K x ≤ 1 := by
  change (QuotientAddGroup.mk' _ (algebraMap K (v.adicCompletion K) x)) = 0 ↔ _
  change ((algebraMap K (v.adicCompletion K) x : v.adicCompletion K) : locals (K := K) v)=0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]; exact (mem_adicCompletionIntegers R K v).trans
    (by exact iff_of_eq (congrArg (· ≤ 1) (valuedAdicCompletion_eq_valuation' v x)))

private lemma isolate [IsPrincipalIdealRing R] (v : HeightOneSpectrum R) (x : K) :
    ∃ t : K, part v t = part v x ∧ ∀ w ≠ v, part w t = 0 := by
  obtain ⟨π,hπ⟩ := IsPrincipalIdealRing.principal v.asIdeal
  change v.asIdeal = span {π} at hπ
  have nz : π ≠ 0 := by intro h; exact v.ne_bot (hπ.trans (span_singleton_eq_bot.mpr h))
  have prime : Prime π := (span_singleton_prime nz).mp (hπ ▸ v.isPrime)
  obtain ⟨⟨a,d⟩,hx⟩ := IsLocalization.surj R⁰ x
  have dn := nonZeroDivisors.ne_zero d.prop
  obtain ⟨s,hs,nd⟩ := (FiniteMultiplicity.of_prime_left prime dn).exists_eq_pow_mul_and_not_dvd
  let k := multiplicity π d.val
  change d.val=π^k*s at hs
  obtain ⟨u,b,bez⟩ : IsCoprime (π^k) s := (prime.irreducible.coprime_iff_not_dvd.mpr nd).pow_left
  let i := algebraMap R K
  have nn : i π ≠ 0 := (IsFractionRing.injective R K).ne_iff' (map_zero i) |>.mpr nz
  have sn : i s ≠ 0 := by
    apply (IsFractionRing.injective R K).ne_iff' (map_zero i) |>.mpr
    intro h; exact dn (by simp [hs,h])
  let t := i (a*b)/(i π)^k
  have eq : x=t+i (a*u)/i s := by
    change x*i d.val=i a at hx; rw [hs,map_mul,map_pow] at hx
    have e := congrArg i bez; simp only [map_add,map_mul,map_pow,map_one] at e
    dsimp only [t]; rw [map_mul,map_mul]; field_simp [nn,sn]; linear_combination hx - (i a)*e
  have integral (w : HeightOneSpectrum R) (c e : R) (ok : e ∉ w.asIdeal) :
      part w (i c/i e) = 0 := by
    rw [part_zero,map_div₀]; simp only [i,valuation_of_algebraMap,intValuation_eq_one_iff.mpr ok,
      div_one]; exact w.intValuation_le_one c
  refine ⟨t,?_,fun w hw ↦ ?_⟩
  · rw [eq,map_add,integral v (a*u) s (by simpa [hπ,mem_span_singleton] using nd),add_zero]
  · change part w (i (a*b)/i π^k)=0; rw [← map_pow]
    apply integral; intro h
    have incl : v.asIdeal ≤ w.asIdeal := hπ ▸ (span_singleton_le_iff_mem _).mpr
      (w.isPrime.mem_of_pow_mem k h)
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top incl)).symm

/-- **Fractions modulo integers are the direct sum of the completed local principal parts.**
Let $R$ be a Dedekind domain of trivial class group, with fraction field $K$. Diagonal
expansion induces an additive isomorphism from $K/R$ onto the direct sum, over nonzero
primes, of the completed fields modulo their valuation rings.

Source: Brian Conrad, Math 248A, *A lattice in the adele ring*, Theorem 2.0.1, p. 2,
<https://math.stanford.edu/~conrad/248APage/handouts/adelelattice.pdf>. -/
public theorem completed_principal_parts (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    ∃ e : K ⧸ (algebraMap R K).toAddMonoidHom.range ≃+
      (Π₀ v : HeightOneSpectrum R, v.adicCompletion K ⧸ (v.adicCompletionIntegers K).toAddSubgroup),
      ∀ x : K, ∀ v, e (QuotientAddGroup.mk' _ x) v =
        QuotientAddGroup.mk' _ (algebraMap K (v.adicCompletion K) x) := by
  classical
  let f : K →+ (Π₀ v : HeightOneSpectrum R, locals (K := K) v) :=
    { toFun := fun x ↦ ⟨fun v ↦ part v x, Trunc.mk ⟨(Support.finite R x).toFinset.val,fun v ↦ by
        by_cases h : v ∈ Support R x
        · exact Or.inl (by simpa using h)
        · exact Or.inr ((part_zero v x).mpr (le_of_not_gt h))⟩⟩
      map_zero' := by ext v; exact map_zero (part v)
      map_add' := fun x y ↦ by ext v; exact map_add (part v) x y }
  have onto : Function.Surjective f := by
    intro x; induction x using DFinsupp.induction₂ with
    | h0 => exact ⟨0,map_zero f⟩
    | ha v b z _ _ ih =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
      let I := (v.adicCompletionIntegers K).toAddSubgroup
      have ho : IsOpen {w : v.adicCompletion K | w-y ∈ I} :=
        (Valued.isOpen_valuationSubring _).preimage (continuous_id.sub continuous_const)
      obtain ⟨w,hw⟩ := (denseRange_algebraMap K v).exists_mem_open ho ⟨y,by simp [I]⟩
      obtain ⟨t,ht,elsewhere⟩ := isolate v w
      refine ⟨a+t,?_⟩; rw [map_add]; congr 1; ext j; by_cases h : v=j
      · subst j; rw [DFinsupp.single_eq_same]
        exact ht.trans (QuotientAddGroup.eq_iff_sub_mem.mpr hw)
      · rw [DFinsupp.single_eq_of_ne (Ne.symm h)]; exact elsewhere j (Ne.symm h)
  have ker : (algebraMap R K).toAddMonoidHom.range=f.ker := by
    ext x; constructor
    · rintro ⟨a,rfl⟩; change f _=0; ext v; exact (part_zero v _).mpr (v.valuation_le_one a)
    · intro h; apply mem_integers_of_valuation_le_one K x; intro v
      exact (part_zero v _).mp (congrArg (fun z ↦ z v) (show f x=0 from h))
  exact ⟨QuotientAddGroup.liftEquiv _ onto ker,fun _ _ ↦ rfl⟩

end MathlibExt.NumberTheory
