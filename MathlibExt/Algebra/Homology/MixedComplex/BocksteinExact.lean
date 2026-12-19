/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.BocksteinModel
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Nonsplit coefficient sequences in the mixed Bockstein model

The coordinate model preserves an actual short exact coefficient sequence
because each term is a finite product of the input module. The sequence
`ℤ → ℤ → ZMod 3`, with first map multiplication by three, is short exact and
has no right inverse. Its degree-one image in the mixed model remains nonsplit.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace MixedComplex.BocksteinModel

/-- The pair-coordinate coefficient functor. -/
def pairFunctor : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} ℤ where
  obj M := pair M
  map g := coefficientComponent g 1
  map_id M := by apply ModuleCat.hom_ext; ext p <;> rfl
  map_comp g h := by apply ModuleCat.hom_ext; ext p <;> rfl

instance pairFunctor_additive : (pairFunctor.{u}).Additive where
  map_add g h := by apply ModuleCat.hom_ext; ext p <;> rfl

/-- Finite pair coordinates preserve exact coefficient sequences. -/
theorem pairFunctor_shortExact (S : ShortComplex (ModuleCat.{u} ℤ)) (hS : S.ShortExact) :
    (S.map pairFunctor).ShortExact where
  exact := by
    have h := hS.exact
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
    intro p
    constructor
    · intro hp
      have h₁ : S.g.hom p.1 = 0 := congrArg Prod.fst hp
      have h₂ : S.g.hom p.2 = 0 := congrArg Prod.snd hp
      obtain ⟨x₁, hx₁⟩ := (h p.1).1 h₁
      obtain ⟨x₂, hx₂⟩ := (h p.2).1 h₂
      exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩
    · rintro ⟨x, hx⟩
      have hx₁ : S.f.hom x.1 = p.1 := congrArg Prod.fst hx
      have hx₂ : S.f.hom x.2 = p.2 := congrArg Prod.snd hx
      exact Prod.ext ((h p.1).2 ⟨x.1, hx₁⟩) ((h p.2).2 ⟨x.2, hx₂⟩)
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    have h := (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
    intro p q hpq
    exact Prod.ext (h (congrArg Prod.fst hpq)) (h (congrArg Prod.snd hpq))
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    have h := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
    intro p
    obtain ⟨x₁, hx₁⟩ := h p.1
    obtain ⟨x₂, hx₂⟩ := h p.2
    exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

/-- The actual mixed sequence associated with the coefficient sequence. -/
abbrev coefficientSequence (S : ShortComplex (ModuleCat.{u} ℤ)) :=
  S.map coefficientFunctor

/-- Every degree of the mixed coordinate sequence is short exact. -/
theorem coefficientSequence_shortExact (S : ShortComplex (ModuleCat.{u} ℤ))
    (hS : S.ShortExact) :
    ((coefficientSequence S).map (MixedComplex.underlyingFunctor (ModuleCat ℤ))).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  cases n with
  | zero =>
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      intro p
      constructor
      · intro _
        refine ⟨0, ?_⟩
        ext i
        exact Fin.elim0 i
      · intro _
        ext i
        exact Fin.elim0 i
    · rw [ModuleCat.mono_iff_injective]
      intro p q _
      ext i
      exact Fin.elim0 i
    · rw [ModuleCat.epi_iff_surjective]
      intro p
      refine ⟨0, ?_⟩
      ext i
      exact Fin.elim0 i
  | succ n =>
    cases n with
    | zero => exact pairFunctor_shortExact S hS
    | succ n => exact pairFunctor_shortExact (S.map pairFunctor) (pairFunctor_shortExact S hS)

abbrev integers : ModuleCat ℤ := ModuleCat.of ℤ ℤ
abbrev modThree : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 3)

/-- The original integral multiplication-by-three map. -/
def multiplyThree : integers ⟶ integers := ModuleCat.ofHom ((3 : ℤ) • LinearMap.id)

/-- The actual quotient coefficient map. -/
def reduction : integers ⟶ modThree := ModuleCat.ofHom
  { toFun z := (z : ZMod 3)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp [smul_eq_mul, zsmul_eq_mul] }

/-- Multiplication by three followed by reduction is zero. -/
@[reassoc (attr := simp)]
theorem multiplyThree_reduction : multiplyThree ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  ext z
  simp [multiplyThree, reduction, smul_eq_mul]

/-- The actual nonsplit coefficient short complex. -/
def coefficientThree : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk multiplyThree reduction multiplyThree_reduction

/-- Exactness of multiplication by three and reduction modulo three. -/
theorem coefficientThree_shortExact : coefficientThree.ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro z
    constructor
    · intro hz
      change (z : ZMod 3) = 0 at hz
      obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).1 hz
      refine ⟨x, ?_⟩
      change 3 * x = z
      exact hx.symm
    · rintro ⟨x, hx⟩
      change (z : ZMod 3) = 0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).2
      refine ⟨x, ?_⟩
      change 3 * x = z at hx
      exact hx.symm
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    intro x y h
    change 3 * x = 3 * y at h
    exact (mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0)) h
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    exact ZMod.intCast_surjective

/-- No integral linear right inverse exists for the coefficient quotient. -/
theorem reduction_no_section : ¬ ∃ s : modThree ⟶ integers, s ≫ reduction = 𝟙 modThree := by
  rintro ⟨s, hs⟩
  have hzero : (3 : ℤ) • s.hom (1 : ZMod 3) = 0 := by
    rw [← s.hom.map_smul]
    have h : (3 : ℤ) • (1 : ZMod 3) = 0 := by norm_num
    rw [h, map_zero]
  have hvalue : s.hom (1 : ZMod 3) = 0 := by
    change (3 : ℤ) * s.hom (1 : ZMod 3) = 0 at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  have hread := congrArg (fun f : modThree ⟶ modThree => f.hom (1 : ZMod 3)) hs
  change (s.hom (1 : ZMod 3) : ZMod 3) = 1 at hread
  rw [hvalue] at hread
  norm_num at hread

/-- The coefficient short exact sequence is genuinely nonsplit. -/
theorem coefficientThree_not_split : ¬ Nonempty coefficientThree.Splitting := by
  rintro ⟨h⟩
  exact reduction_no_section ⟨h.s, h.s_g⟩

/-- The mixed sequence retains the original nonsplit coefficient maps. -/
abbrev bocksteinSequence := coefficientSequence coefficientThree

theorem bocksteinSequence_shortExact :
    (bocksteinSequence.map (MixedComplex.underlyingFunctor (ModuleCat ℤ))).ShortExact :=
  coefficientSequence_shortExact coefficientThree coefficientThree_shortExact

/-- The degree-one coordinate pair sequence still has no splitting. -/
theorem bockstein_degree_one_not_split :
    ¬ Nonempty ((bocksteinSequence.map (MixedComplex.underlyingFunctor (ModuleCat ℤ))).map
      (HomologicalComplex.eval (ModuleCat ℤ) (.down ℕ) 1)).Splitting := by
  rintro ⟨h⟩
  let inl : modThree ⟶ pair modThree :=
    ModuleCat.ofHom (LinearMap.inl ℤ (ZMod 3) (ZMod 3))
  let fst : pair integers ⟶ integers := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
  apply reduction_no_section
  refine ⟨inl ≫ h.s ≫ fst, ?_⟩
  apply ModuleCat.hom_ext
  ext z
  have hz := congrArg (fun f : pair modThree ⟶ pair modThree => f.hom (z, (0 : ZMod 3))) h.s_g
  exact congrArg Prod.fst hz

/-- Every four-coordinate positive-degree coefficient sequence is nonsplit. -/
theorem bockstein_degree_ge_two_not_split (n : ℕ) :
    ¬ Nonempty ((bocksteinSequence.map (MixedComplex.underlyingFunctor (ModuleCat ℤ))).map
      (HomologicalComplex.eval (ModuleCat ℤ) (.down ℕ) (n + 2))).Splitting := by
  rintro ⟨h⟩
  let inl : modThree ⟶ quad modThree := ModuleCat.ofHom
    { toFun z := ((z, 0), (0, 0))
      map_add' := by intro x y; ext <;> simp
      map_smul' := by intro r x; ext <;> simp }
  let fst : quad integers ⟶ integers := ModuleCat.ofHom
    { toFun p := p.1.1
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
  apply reduction_no_section
  refine ⟨inl ≫ h.s ≫ fst, ?_⟩
  apply ModuleCat.hom_ext
  ext z
  have hz := congrArg (fun f : quad modThree ⟶ quad modThree => f.hom ((z, 0), (0, 0))) h.s_g
  exact congrArg (fun p : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) => p.1.1) hz

end MixedComplex.BocksteinModel
