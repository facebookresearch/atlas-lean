/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FreeGroupCohomology.Cocycles
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.Tactic

/-!
# Dimension shifting for cohomology of a free group
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits groupCohomology
namespace FreeRegularCohomology
variable {S : Type} {A B : Rep.{0} ℤ (FreeGroup S)}

lemma epi_first (p : A ⟶ B) [Epi p] : Epi ((functor ℤ (FreeGroup S) 1).map p) := by
  apply (ModuleCat.epi_iff_surjective _).mpr; intro y
  induction y using H1_induction_on with
  | h z =>
    obtain ⟨v, hv⟩ := Classical.axiomOfChoice fun s : S =>
      (Rep.epi_iff_surjective p).mp inferInstance ((values B z) s)
    let x := (values A).symm v
    refine ⟨H1π A x, ?_⟩
    change groupCohomology.map (MonoidHom.id _) p 1 (H1π A x) = _
    rw [H1π_comp_map_apply]; congr 1
    apply (values B).injective; funext s
    rw [values_apply]; change p.hom (x (FreeGroup.of s)) = _
    have e : x (FreeGroup.of s) = v s := (values_apply A x s).symm.trans
      (congrFun ((values A).apply_symm_apply v) s)
    rw [e]; exact hv s

private abbrev botInc := (⊥ : Subgroup (FreeGroup S)).subtype
private abbrev restricted (A : Rep.{0} ℤ (FreeGroup S)) := Rep.res botInc A
private abbrev coinduced (A : Rep.{0} ℤ (FreeGroup S)) := Rep.coind botInc (restricted A)
private abbrev embed (A : Rep.{0} ℤ (FreeGroup S)) : A ⟶ coinduced A :=
  Rep.resCoindToHom botInc A (restricted A) (𝟙 _)
private instance embedMono (A : Rep.{0} ℤ (FreeGroup S)) : Mono (embed A) := by
  apply (Rep.mono_iff_injective _).mpr; intro x y h
  have e := congrArg (fun a : coinduced A => a.1 1) h
  change A.ρ 1 x = A.ρ 1 y at e; simpa using e
private lemma acyclic (A : Rep.{0} ℤ (FreeGroup S)) (n : ℕ) :
    IsZero (groupCohomology (coinduced A) (n + 1)) :=
  (isZero_groupCohomology_succ_of_subsingleton (restricted A) n).of_iso
    (groupCohomology.coindIso (restricted A) (n + 1))

private abbrev seq (A : Rep.{0} ℤ (FreeGroup S)) :=
  ShortComplex.mk _ _ (cokernel.condition (embed A))
private lemma ses (A : Rep.{0} ℤ (FreeGroup S)) : (seq A).ShortExact :=
  { exact := ShortComplex.exact_cokernel (embed A) }

/-- **Free-group cohomology vanishes in every degree greater than one.** This holds for
all integral representations, not just regular coefficients. Lifting freely specified values
of crossed homomorphisms proves surjectivity on first cohomology along a coefficient
surjection. Embedding the representation in functions coinduced from the trivial subgroup
and using the coefficient exact sequence then gives the vanishing in all higher degrees.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336, for a finite connected graph with group-ring coefficients.
The proof for arbitrary coefficients and arbitrary free rank is derived here. -/
lemma higher_zero (A : Rep.{0} ℤ (FreeGroup S)) (n : ℕ) : IsZero (groupCohomology A (n + 2)) := by
  induction n generalizing A with
  | zero =>
    let X := seq A
    let h := ses A
    have : Epi (δ h 1 2 rfl) := epi_δ_of_isZero h 1 (acyclic A 1)
    apply IsZero.of_epi_eq_zero (δ h 1 2 rfl)
    let p := (functor ℤ (FreeGroup S) 1).map X.g
    have : Epi X.g := h.epi_g
    have : Epi p := epi_first X.g
    apply (cancel_epi p).mp; rw [comp_zero]; exact (mapShortComplex₃ h (i := 1) rfl).zero
  | succ n ih =>
    let h := ses A
    have : Epi (δ h (n + 2) (n + 3) rfl) := epi_δ_of_isZero h (n + 2) (acyclic A (n + 2))
    exact IsZero.of_epi (δ h (n + 2) (n + 3) rfl) (ih _)

end FreeRegularCohomology
