/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.LocalProperties.Invertible
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Constant fibre rank at the maximal ideals of a reduced Jacobson ring

Let `R` be a reduced Jacobson ring, for example a reduced finitely generated algebra over a field,
and `M` a finitely generated `R`-module. If the fibre `M ⧸ m • ⊤` has the same dimension `n` over
`R ⧸ m` at every maximal ideal `m` of `R`, then `M` is projective.

`Module.projective_of_isReduced_of_finrank_fiber_constant`, in
`MathlibExt.RingTheory.Spectrum.Prime.ConstantFiberRank`, proves projectivity over any reduced
ring from a constant fibre dimension at every prime. The results here need the fibre dimension
only at the maximal ideals, at the price of assuming the ring Jacobson.

## Main results

* `Module.projective_of_isJacobsonRing_of_finrank_quotient_smul_top_constant`: over a reduced
  Jacobson ring, a finitely generated module whose fibres at the maximal ideals all have dimension
  `n` is projective.
* `Algebra.FiniteType.projective_of_finrank_quotient_smul_top_constant`: the same over a reduced
  finitely generated algebra over a field. This is the ring form of the statement that a coherent
  sheaf on an algebraic variety whose fibres all have dimension `n` is locally free of rank `n`.

## Implementation notes

The proof follows Milne. Fix a maximal ideal `m`, lift a basis of the fibre at `m` to elements
`x₁, …, xₙ` of `M`, and let `φ : Rⁿ → M` send the standard basis to them. By Nakayama's lemma some
`f ∉ m` maps `M` into the range of `φ`. At a maximal ideal `q` with `f ∉ q`, the map of fibres
`(R ⧸ q)ⁿ → M ⧸ q • ⊤` is then surjective, hence bijective as both sides have dimension `n`, so
each coordinate of an element `k` of the kernel of `φ` lies in `q`. Hence `f • kᵢ` lies in every
maximal ideal, and so vanishes, as the Jacobson radical of a reduced Jacobson ring is zero. Thus
`φ` becomes an isomorphism after localizing at `m`, so `M` is flat, its rank at every maximal
ideal is `n`, and `Module.FinitePresentation.of_finite_of_flat_of_rankAtStalk_constant` makes it
finitely presented, hence projective.

## References

* J. S. Milne, *Algebraic Geometry*, version 5.10 (2008), Proposition 13.1 and Lemma 13.2, p. 189,
  <https://www.jmilne.org/math/CourseNotes/AG510.pdf>.
-/

@[expose] public section

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

-- In a reduced Jacobson ring, an element that lies in every maximal ideal is zero.
private lemma eq_zero_of_forall_mem_isMaximal [IsReduced R] [IsJacobsonRing R] {r : R}
    (hr : ∀ q : Ideal R, q.IsMaximal → r ∈ q) : r = 0 := by
  have h : (⊥ : Ideal R).jacobson = ⊥ := IsJacobsonRing.out ‹IsJacobsonRing R› Ideal.isRadical_bot
  have hmem : r ∈ (⊥ : Ideal R).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    exact fun q hq => hr q hq.2
  rw [h] at hmem
  exact (Submodule.mem_bot R).mp hmem

-- The image in the fibre at `q` of a linear combination of elements of `M`.
private lemma mk_linearCombination {n : ℕ} (q : Ideal R) (x : Fin n → M) (a : Fin n → R) :
    (Submodule.Quotient.mk (Fintype.linearCombination R x a) : M ⧸ q • (⊤ : Submodule R M)) =
      Fintype.linearCombination (R ⧸ q) (fun j => Submodule.Quotient.mk (x j))
        (fun j => Ideal.Quotient.mk q (a j)) := by
  simp only [Fintype.linearCombination_apply, Module.Quotient.mk_smul_mk]
  exact map_sum (q • (⊤ : Submodule R M)).mkQ _ _

-- The local step: the localization of `M` at a maximal ideal `m` is free of rank `n`.
private lemma exists_basis_localizedModule [IsReduced R] [IsJacobsonRing R] [Module.Finite R M]
    {n : ℕ} (h : ∀ q : Ideal R, q.IsMaximal →
      finrank (R ⧸ q) (M ⧸ q • (⊤ : Submodule R M)) = n)
    (m : Ideal R) [hm : m.IsMaximal] :
    Nonempty (Basis (Fin n) (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) := by
  classical
  let _ := Ideal.Quotient.field m
  let b := Module.finBasisOfFinrankEq (R ⧸ m) (M ⧸ m • (⊤ : Submodule R M)) (h m hm)
  choose x hx using fun i => Submodule.Quotient.mk_surjective (m • (⊤ : Submodule R M)) (b i)
  let φ : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R x
  -- the lifts generate the fibre at `m`
  have hsup : (⊤ : Submodule R M) ≤ LinearMap.range φ ⊔ m • ⊤ := by
    intro y _
    choose c hc using fun i => Ideal.Quotient.mk_surjective (b.repr (Submodule.Quotient.mk y) i)
    have hy : Submodule.Quotient.mk (p := m • (⊤ : Submodule R M)) (y - φ c) = 0 := by
      rw [Submodule.Quotient.mk_sub, mk_linearCombination, sub_eq_zero]
      simp only [Fintype.linearCombination_apply, hx, hc]
      exact (b.sum_repr _).symm
    have hy' := (Submodule.Quotient.mk_eq_zero _).mp hy
    have := Submodule.add_mem_sup (LinearMap.mem_range_self φ c) hy'
    simpa using this
  -- Nakayama's lemma gives `f ∉ m` with `f • M` in the range of `φ`
  obtain ⟨f, hf1, hfle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (N := LinearMap.range φ) (N' := ⊤) (P := ⊤) (I := m) Module.Finite.fg_top le_rfl hsup
  have hfm : f ∉ m := by
    intro hfm'
    apply hm.ne_top
    rw [Ideal.eq_top_iff_one]
    have := m.sub_mem hfm' hf1
    simpa using this
  have hf : ∀ y : M, ∃ a, φ a = f • y := fun y =>
    hfle (Submodule.smul_mem_pointwise_smul y f ⊤ trivial)
  -- `f` kills the kernel of `φ`
  have hker : ∀ k, φ k = 0 → ∀ i, f * k i = 0 := by
    intro k hk i
    apply eq_zero_of_forall_mem_isMaximal
    intro q hq
    by_cases hfq : f ∈ q
    · exact q.mul_mem_right _ hfq
    refine q.mul_mem_left _ ?_
    let _ := Ideal.Quotient.field q
    let ψ : (Fin n → R ⧸ q) →ₗ[R ⧸ q] M ⧸ q • (⊤ : Submodule R M) :=
      Fintype.linearCombination (R ⧸ q) (fun j => Submodule.Quotient.mk (x j))
    have hu : Ideal.Quotient.mk q f ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    have hsurj : Function.Surjective ψ := by
      intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨a, ha⟩ := hf y
      refine ⟨(Ideal.Quotient.mk q f)⁻¹ • fun j => Ideal.Quotient.mk q (a j), ?_⟩
      rw [map_smul, ← mk_linearCombination, ha, ← Module.Quotient.mk_smul_mk, smul_smul,
        inv_mul_cancel₀ hu, one_smul]
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ)
      (by rw [finrank_fin_fun, h q hq])).mpr hsurj
    have h0 : (fun j => Ideal.Quotient.mk q (k j)) = 0 :=
      hinj (by rw [map_zero, ← mk_linearCombination]; exact congrArg _ hk)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h0 i)
  -- so `φ` becomes an isomorphism after localizing at `m`
  let S := m.primeCompl
  have hfS : f ∈ S := hfm
  let g : (Fin n → R) →ₗ[R] LocalizedModule S M := LocalizedModule.mkLinearMap S M ∘ₗ φ
  have hg : IsLocalizedModule S g := by
    refine ⟨fun s => IsLocalizedModule.map_units (LocalizedModule.mkLinearMap S M) s,
      fun z => ?_, fun {a₁ a₂} he => ?_⟩
    · obtain ⟨⟨y, t⟩, hyt⟩ := IsLocalizedModule.surj S (LocalizedModule.mkLinearMap S M) z
      obtain ⟨a, ha⟩ := hf y
      refine ⟨⟨a, ⟨f, hfS⟩ * t⟩, ?_⟩
      simp only [g, LinearMap.comp_apply, ha, map_smul]
      rw [← hyt, mul_smul]
      rfl
    · obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S)
        (f := LocalizedModule.mkLinearMap S M) he
      refine ⟨⟨f, hfS⟩ * c, ?_⟩
      have hk : φ ((c : R) • (a₁ - a₂)) = 0 := by
        rw [map_smul, map_sub, smul_sub, sub_eq_zero]
        exact hc
      funext i
      have := hker _ hk i
      simp only [Submonoid.smul_def, Submonoid.coe_mul, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul] at this ⊢
      linear_combination this
  exact ⟨Basis.ofIsLocalizedModule (Localization.AtPrime m) S g (Pi.basisFun R (Fin n))⟩

/-- **Constant fibre rank at the maximal ideals gives a projective module.** Let `R` be a reduced
Jacobson ring and `M` a finitely generated `R`-module such that the fibre `M ⧸ m • ⊤` has
dimension `n` over `R ⧸ m` for every maximal ideal `m` of `R`, with the same `n` for every `m`.
Then `M` is projective. Milne's Proposition 13.1 states that a coherent sheaf on an algebraic
variety whose fibres all have dimension `n` is locally free of rank `n`. This generalises its
affine implication to arbitrary reduced Jacobson rings. Reference: J. S. Milne, *Algebraic
Geometry*, version 5.10 (2008), Proposition 13.1 and Lemma 13.2, p. 189,
<https://www.jmilne.org/math/CourseNotes/AG510.pdf>. -/
theorem projective_of_isJacobsonRing_of_finrank_quotient_smul_top_constant [IsReduced R]
    [IsJacobsonRing R] [Module.Finite R M] (n : ℕ)
    (h : ∀ m : Ideal R, m.IsMaximal → finrank (R ⧸ m) (M ⧸ m • (⊤ : Submodule R M)) = n) :
    Module.Projective R M := by
  have hb := fun (m : Ideal R) (_ : m.IsMaximal) => exists_basis_localizedModule h m
  have : Module.Flat R M := by
    refine Module.flat_of_isLocalized_maximal R M (fun P _ => LocalizedModule P.primeCompl M)
      (fun P _ => LocalizedModule.mkLinearMap P.primeCompl M) fun P _ => ?_
    obtain ⟨b⟩ := hb P ‹_›
    have := Module.Free.of_basis b
    exact Module.Flat.trans R (Localization.AtPrime P) _
  have : Module.FinitePresentation R M :=
    Module.FinitePresentation.of_finite_of_flat_of_rankAtStalk_constant n fun p _ => by
      obtain ⟨b⟩ := hb p ‹_›
      rw [rankAtStalk, finrank_eq_card_basis b, Fintype.card_fin]
  exact Module.Flat.projective_of_finitePresentation

end Module

/-- **Milne, *Algebraic Geometry*, Proposition 13.1, ring form.** Let `R` be a reduced finitely
generated algebra over a field `k` and `M` a finitely generated `R`-module such that the fibre
`M ⧸ m • ⊤` has dimension `n` over `R ⧸ m` for every maximal ideal `m` of `R`, with the same `n`
for every `m`. Then `M` is projective. Reference: J. S. Milne, *Algebraic Geometry*, version
5.10 (2008), Proposition 13.1 and Lemma 13.2, p. 189,
<https://www.jmilne.org/math/CourseNotes/AG510.pdf>. -/
theorem Algebra.FiniteType.projective_of_finrank_quotient_smul_top_constant (k : Type*)
    {R M : Type*} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsReduced R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℕ)
    (h : ∀ m : Ideal R, m.IsMaximal →
      Module.finrank (R ⧸ m) (M ⧸ m • (⊤ : Submodule R M)) = n) :
    Module.Projective R M :=
  haveI := isJacobsonRing_of_finiteType (A := k) (B := R)
  Module.projective_of_isJacobsonRing_of_finrank_quotient_smul_top_constant n h
