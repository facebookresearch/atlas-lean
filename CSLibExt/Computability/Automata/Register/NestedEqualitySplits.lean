/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Determinization
public import CSLibExt.Computability.Automata.Register.NestedEqualitySynthesis
public import CSLibExt.Foundations.Nominal.ImaginaryPartitionBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Imaginary support system, split bounds, and configuration bounds for nested equality atoms

Least supports fail in the real sort of nested equality atoms `(Atom₁ × Atom₂, =₁, =)`
(`not_supportIntersection_nestedEqStructure`). Passing to the two-sorted imaginary domain
`NestedImag Atom₁ Atom₂ := Atom₁ ⊕ (Atom₁ × Atom₂)` — consisting of `=₁`-equivalence classes
`Sum.inl a` together with atom pairs `Sum.inr (a, b)` under deductive closure
`dcl (Sum.inr (a, b)) = {Sum.inl a, Sum.inr (a, b)}` — equips the automorphism group
`RelAut (nestedEqStructure Atom₁ Atom₂)` with a `DclSystem` structure (`dclSystem_nestedEq`), used
for a restricted case (nested equality atoms) of the deterministic-collapse question
`NRA ∩ co-NRA = DRA` for register automata, related to Klin, Lasota and Toruńczyk (FoSSaCS 2021).

## Main definitions

* `NestedImag Atom₁ Atom₂`: the imaginary sort `Atom₁ ⊕ (Atom₁ × Atom₂)` with its canonical
  `RelAut (nestedEqStructure Atom₁ Atom₂)`-action.
* `dclSystem_nestedEq Atom₁ Atom₂`: the `DclSystem` over `NestedImag Atom₁ Atom₂` with universal
  container bound `univBound N = N + N * N`.
* `nestedUniversalBound Q r`: for a universal unambiguous automaton over two infinite nested
  equality sorts with finite state type `Q` and `r` registers, a bound on the number of reachable
  configurations with nonempty continuation language after any fixed word.

## Main results

* `realSupport_of_supports`: for nonempty `Atom₂`, every finite imaginary support `S` of `x` yields
  a real pair support `P : Finset (Atom₁ × Atom₂)` of `x` with `P.card ≤ S.card`.
* For finite control and two infinite atom sorts, `hasAtMostOrbits_config_nestedEq` bounds the
  number of configuration orbits by the number of states times $(r^2+1)^r$, where $r$ is the
  register count.
* `card_le_of_nonemptyReachable_nestedEq`: for a universal unambiguous automaton with finite
  control over two infinite nested equality sorts and any number of registers `r`, after any fixed
  word at most `nestedUniversalBound Q r` reachable configurations have nonempty continuation
  language.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Two-sorted imaginary domain `Atom₁ ⊕ (Atom₁ × Atom₂)` -/

/-- Two-sorted imaginary domain `Atom₁ ⊕ (Atom₁ × Atom₂)` for nested equality atoms: `Sum.inl a`
represents the `=₁`-equivalence class `{a} × Atom₂`, and `Sum.inr p` represents the atom `p`. -/
abbrev NestedImag (Atom₁ Atom₂ : Type*) : Type _ :=
  Atom₁ ⊕ (Atom₁ × Atom₂)

section ImaginaryAction

variable {Atom₁ Atom₂ : Type*}

noncomputable instance instMulActionNestedImag :
    MulAction (RelAut (nestedEqStructure Atom₁ Atom₂)) (NestedImag Atom₁ Atom₂) where
  smul π
    | .inl a => .inl (RelAut.fstPerm π a)
    | .inr p => .inr (π • p)
  one_smul
    | .inl a => congrArg Sum.inl (by simp [RelAut.fstPerm_one])
    | .inr p => congrArg Sum.inr (one_smul _ p)
  mul_smul π σ
    | .inl a => congrArg Sum.inl (by simp [RelAut.fstPerm_mul])
    | .inr p => congrArg Sum.inr (mul_smul π σ p)

@[simp]
theorem nestedImag_smul_inl (π : RelAut (nestedEqStructure Atom₁ Atom₂)) (a : Atom₁) :
    (π • (Sum.inl a : NestedImag Atom₁ Atom₂)) = Sum.inl (RelAut.fstPerm π a) := rfl

@[simp]
theorem nestedImag_smul_inr (π : RelAut (nestedEqStructure Atom₁ Atom₂)) (p : Atom₁ × Atom₂) :
    (π • (Sum.inr p : NestedImag Atom₁ Atom₂)) = Sum.inr (π • p) := rfl

/-- On the class-and-pair imaginary domain of nested equality atoms with decidable equality on both
sorts, a class closes to its singleton; a pair closes to the set consisting of the pair and its
first-coordinate class. -/
def nestedDcl [DecidableEq Atom₁] [DecidableEq Atom₂] :
    NestedImag Atom₁ Atom₂ → Finset (NestedImag Atom₁ Atom₂)
  | .inl a => {Sum.inl a}
  | .inr p => {Sum.inl p.1, Sum.inr p}

private def inlPart [DecidableEq Atom₁] (S : Finset (NestedImag Atom₁ Atom₂)) : Finset Atom₁ :=
  S.biUnion fun
    | .inl a => {a}
    | .inr _ => ∅

private def inrPart [DecidableEq Atom₁] [DecidableEq Atom₂]
    (S : Finset (NestedImag Atom₁ Atom₂)) : Finset (Atom₁ × Atom₂) :=
  S.biUnion fun
    | .inl _ => ∅
    | .inr p => {p}

private def fibPart [DecidableEq Atom₁] [DecidableEq Atom₂]
    (S : Finset (NestedImag Atom₁ Atom₂)) (a : Atom₁) : Finset Atom₂ :=
  ((inrPart S).filter fun p => p.1 = a).image Prod.snd

private theorem mem_inlPart [DecidableEq Atom₁] {S : Finset (NestedImag Atom₁ Atom₂)} {a : Atom₁} :
    a ∈ inlPart S ↔ Sum.inl a ∈ S := by
  simp only [inlPart, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, ha⟩
    cases u with
    | inl a' => exact Finset.mem_singleton.mp ha ▸ hu
    | inr _ => exact absurd ha (Finset.notMem_empty _)
  · exact fun h => ⟨Sum.inl a, h, Finset.mem_singleton_self a⟩

private theorem mem_inrPart [DecidableEq Atom₁] [DecidableEq Atom₂]
    {S : Finset (NestedImag Atom₁ Atom₂)} {p : Atom₁ × Atom₂} :
    p ∈ inrPart S ↔ Sum.inr p ∈ S := by
  simp only [inrPart, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, hp⟩
    cases u with
    | inl _ => exact absurd hp (Finset.notMem_empty _)
    | inr p' => exact Finset.mem_singleton.mp hp ▸ hu
  · exact fun h => ⟨Sum.inr p, h, Finset.mem_singleton_self p⟩

private theorem mem_fibPart [DecidableEq Atom₁] [DecidableEq Atom₂]
    {S : Finset (NestedImag Atom₁ Atom₂)} {a : Atom₁} {b : Atom₂} :
    b ∈ fibPart S a ↔ Sum.inr (a, b) ∈ S := by
  simp only [fibPart, Finset.mem_image, Finset.mem_filter, mem_inrPart]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨hp, rfl⟩, rfl⟩
    exact hp
  · exact fun h => ⟨(a, b), ⟨h, rfl⟩, rfl⟩

private theorem fst_mem_inlPart_of_closed [DecidableEq Atom₁] [DecidableEq Atom₂]
    {S : Finset (NestedImag Atom₁ Atom₂)} (hS : ∀ u ∈ S, nestedDcl u ⊆ S)
    {p : Atom₁ × Atom₂} (hp : p ∈ inrPart S) : p.1 ∈ inlPart S := by
  rw [mem_inlPart]
  exact hS (Sum.inr p) (mem_inrPart.mp hp) (by simp [nestedDcl])

private theorem card_inlPart_le [DecidableEq Atom₁]
    (S : Finset (NestedImag Atom₁ Atom₂)) : (inlPart S).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn Sum.inl (fun a ha => mem_inlPart.mp ha) ?_
  intro _ _ _ _ h
  exact Sum.inl.inj h

private theorem card_fibPart_le [DecidableEq Atom₁] [DecidableEq Atom₂]
    (S : Finset (NestedImag Atom₁ Atom₂)) (a : Atom₁) : (fibPart S a).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn (fun b => Sum.inr (a, b)) (fun b hb => mem_fibPart.mp hb) ?_
  intro _ _ _ _ h
  exact (Prod.mk.inj (Sum.inr.inj h)).2

/-- **Nested equality atoms form a `DclSystem`.** For infinite types `Atom₁` and `Atom₂` with
decidable equality, `RelAut (nestedEqStructure Atom₁ Atom₂)` acting on
`NestedImag Atom₁ Atom₂ = Atom₁ ⊕ (Atom₁ × Atom₂)` is a `DclSystem` with closure
`dcl (inl a) = {inl a}`, `dcl (inr (a, b)) = {inl a, inr (a, b)}` and universal-container bound
`univBound N = N + N * N`. -/
noncomputable def dclSystem_nestedEq (Atom₁ Atom₂ : Type*) [Infinite Atom₁] [Infinite Atom₂]
    [DecidableEq Atom₁] [DecidableEq Atom₂] :
    DclSystem (RelAut (nestedEqStructure Atom₁ Atom₂)) (NestedImag Atom₁ Atom₂) where
  dcl := nestedDcl
  mem_dcl_self
    | .inl _ => Finset.mem_singleton_self _
    | .inr _ => by simp [nestedDcl]
  dcl_subset_of_mem {u v} hv := by
    cases u with
    | inl _ => rw [Finset.mem_singleton.mp hv]
    | inr _ =>
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · intro w hw
        rw [Finset.mem_singleton.mp hw]
        simp [nestedDcl]
      · rw [Finset.mem_singleton.mp hv']
  dcl_smul g
    | .inl _ => by simp [nestedDcl]
    | .inr p => by
      ext w
      simp only [nestedDcl, nestedImag_smul_inr, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨Sum.inl p.1, Or.inl rfl, by simp [RelAut.fstPerm_apply g p.1 p.2]⟩
        · exact ⟨Sum.inr p, Or.inr rfl, rfl⟩
      · rintro ⟨_, rfl | rfl, rfl⟩
        · exact Or.inl (by simp [RelAut.fstPerm_apply g p.1 p.2])
        · exact Or.inr rfl
  smul_eq_of_mem_dcl {g u v} hg hv := by
    cases u with
    | inl _ =>
      rw [Finset.mem_singleton.mp hv]
      exact hg
    | inr p =>
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · have hp : g • p = p := Sum.inr.inj hg
        have hf := RelAut.fstPerm_apply g p.1 p.2
        rw [Prod.mk.eta, hp] at hf
        exact congrArg Sum.inl hf
      · rw [Finset.mem_singleton.mp hv']
        exact hg
  support_inter {U S} hU hS g hg := by
    let G := RelAut (nestedEqStructure Atom₁ Atom₂)
    set H := Subgroup.closure
      ({σ : G | ∀ u ∈ U, σ • u = u} ∪ {σ | ∀ u ∈ S, σ • u = u})
    have hmemU : ∀ σ : G, (∀ u ∈ U, σ • u = u) → σ ∈ H := fun σ h =>
      Subgroup.subset_closure (Or.inl h)
    have hmemS : ∀ σ : G, (∀ u ∈ S, σ • u = u) → σ ∈ H := fun σ h =>
      Subgroup.subset_closure (Or.inr h)
    have hfst_inter : ∀ a ∈ inlPart U, a ∈ inlPart S → RelAut.fstPerm g a = a := fun a haU haS =>
      Sum.inl.inj (hg (Sum.inl a) (mem_inlPart.mp haU) (mem_inlPart.mp haS))
    have hfst_mem : (RelAut.wreathFstHom (Atom₂ := Atom₂)) (RelAut.fstPerm g) ∈ H := by
      have hcl := DclSystem.mem_closure_fixing_perm (inlPart U) (inlPart S) (RelAut.fstPerm g)
        hfst_inter
      refine (Subgroup.closure_le (H.comap (RelAut.wreathFstHom (Atom₂ := Atom₂)))).mpr ?_ hcl
      have hw : ∀ (V : Finset (NestedImag Atom₁ Atom₂)), (∀ u ∈ V, nestedDcl u ⊆ V) →
          ∀ ρ : Equiv.Perm Atom₁, (∀ a ∈ inlPart V, ρ • a = a) →
            ∀ u ∈ V, (RelAut.wreathFstHom (Atom₂ := Atom₂)) ρ • u = u := by
        intro V hV ρ hρ u hu
        cases u with
        | inl a =>
          exact congrArg Sum.inl (by
            rw [RelAut.wreathFstHom, MonoidHom.mk'_apply, RelAut.fstPerm_ofWreath]
            exact hρ a (mem_inlPart.mpr hu))
        | inr p =>
          have hp1 : p.1 ∈ inlPart V := fst_mem_inlPart_of_closed hV (mem_inrPart.mpr hu)
          exact congrArg Sum.inr (Prod.ext (hρ p.1 hp1) rfl)
      rintro ρ (hρ | hρ)
      · exact hmemU _ (hw U hU ρ hρ)
      · exact hmemS _ (hw S hS ρ hρ)
    let g₀ : G := (RelAut.wreathFstHom (Atom₂ := Atom₂)) (RelAut.fstPerm g)
    let g' : G := g₀⁻¹ * g
    suffices hg' : g' ∈ H by
      have heq : g = g₀ * g' := by simp [g']
      rw [heq]
      exact H.mul_mem hfst_mem hg'
    have hg₀_fst : RelAut.fstPerm g₀ = RelAut.fstPerm g := by
      change RelAut.fstPerm (RelAut.ofWreath (RelAut.fstPerm g) fun _ => 1) = _
      exact RelAut.fstPerm_ofWreath _ _
    have hfst_g' : RelAut.fstPerm g' = 1 := by
      have hmul : RelAut.fstPerm (g₀ * g') = RelAut.fstPerm g := by
        have heq : g₀ * g' = g := by simp [g']
        rw [heq]
      rw [RelAut.fstPerm_mul, hg₀_fst] at hmul
      exact mul_left_cancel (hmul.trans (mul_one _).symm)
    let τ : Atom₁ → Equiv.Perm Atom₂ := RelAut.sndPerm g'
    have hg'_eq : g' = RelAut.ofWreath 1 τ := by
      have h := RelAut.eq_ofWreath g'
      rwa [hfst_g'] at h
    have hτ_inter : ∀ a, ∀ b ∈ fibPart U a, b ∈ fibPart S a → τ a b = b := by
      intro a b hbU hbS
      have hfix : g • (a, b) = (a, b) :=
        Sum.inr.inj (hg (Sum.inr (a, b)) (mem_fibPart.mp hbU) (mem_fibPart.mp hbS))
      have ha : RelAut.fstPerm g a = a := by
        have h := RelAut.fstPerm_apply g a b
        rwa [hfix] at h
      have hg'p : g' • (a, b) = (a, b) := by
        rw [show g' • (a, b) = g₀⁻¹ • (g • (a, b)) from mul_smul g₀⁻¹ g (a, b), hfix,
          inv_smul_eq_iff]
        exact Prod.ext ha.symm rfl
      rw [hg'_eq] at hg'p
      exact congrArg Prod.snd hg'p
    have hlift₂ : ∀ a, ∀ η ∈ Subgroup.closure
        ({η : Equiv.Perm Atom₂ | ∀ b ∈ fibPart U a, η • b = b} ∪
          {η | ∀ b ∈ fibPart S a, η • b = b}), RelAut.wreathFiberHom a η ∈ H := by
      intro a η hη
      refine (Subgroup.closure_le (H.comap (RelAut.wreathFiberHom a))).mpr ?_ hη
      have hw : ∀ (V : Finset (NestedImag Atom₁ Atom₂)) (η : Equiv.Perm Atom₂),
          (∀ b ∈ fibPart V a, η • b = b) →
            ∀ u ∈ V, (RelAut.wreathFiberHom a η : G) • u = u := by
        intro V η hηV u hu
        cases u with
        | inl c =>
          exact congrArg Sum.inl (by
            rw [RelAut.wreathFiberHom, MonoidHom.mk'_apply, RelAut.fstPerm_ofWreath]; rfl)
        | inr p =>
          refine congrArg Sum.inr (Prod.ext rfl ?_)
          change (Pi.mulSingle a η : Atom₁ → Equiv.Perm Atom₂) p.1 p.2 = p.2
          by_cases hpa : p.1 = a
          · rw [hpa, Pi.mulSingle_eq_same]
            exact hηV p.2 (mem_fibPart.mpr (hpa ▸ hu))
          · rw [Pi.mulSingle_eq_of_ne hpa]; rfl
      rintro η (hηU | hηS)
      · exact hmemU _ (hw U η hηU)
      · exact hmemS _ (hw S η hηS)
    have hfib_ind : ∀ (F : Finset Atom₁) (μ : Atom₁ → Equiv.Perm Atom₂),
        (∀ a, ∀ b ∈ fibPart U a, b ∈ fibPart S a → μ a b = b) →
        (∀ a ∈ inlPart U, a ∉ F → μ a = 1) → RelAut.ofWreath 1 μ ∈ H := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro μ _ hout
        refine hmemU _ fun u hu => ?_
        cases u with
        | inl _ => exact congrArg Sum.inl (by simp [RelAut.fstPerm_ofWreath])
        | inr p =>
          have hp1 : p.1 ∈ inlPart U := fst_mem_inlPart_of_closed hU (mem_inrPart.mpr hu)
          refine congrArg Sum.inr ?_
          rw [RelAut.ofWreath_smul, hout p.1 hp1 (Finset.notMem_empty _)]
          rfl
      | @insert a F _ ih =>
        intro μ hμ hout
        have hdecomp : RelAut.ofWreath 1 μ = RelAut.wreathFiberHom a (μ a) *
            RelAut.ofWreath 1 (Function.update μ a 1) := by
          change RelAut.ofWreath 1 μ =
            RelAut.ofWreath 1 (Pi.mulSingle a (μ a)) * RelAut.ofWreath 1 (Function.update μ a 1)
          rw [RelAut.ofWreath_mul, mul_one]
          congr 1
          funext a'
          by_cases ha' : a' = a
          · subst ha'; simp
          · simp [Pi.mulSingle_eq_of_ne ha', Function.update_of_ne ha']
        rw [hdecomp]
        refine H.mul_mem
          (hlift₂ a (μ a) (DclSystem.mem_closure_fixing_perm _ _ (μ a) (hμ a)))
          (ih (Function.update μ a 1) (fun c b hbU hbS => ?_) fun c hcU hcF => ?_)
        · by_cases hca : c = a
          · subst hca; simp
          · rw [Function.update_of_ne hca]; exact hμ c b hbU hbS
        · by_cases hca : c = a
          · subst hca; simp
          · rw [Function.update_of_ne hca]
            exact hout c hcU fun h => by
              rcases Finset.mem_insert.mp h with hEq | hF
              · exact hca hEq
              · exact hcF hF
    rw [hg'_eq]
    exact hfib_ind (inlPart U) τ hτ_inter fun _ h₁ h₂ => absurd h₁ h₂
  exists_fresh {C A B} hC hA hB := by
    obtain ⟨ρ, hρC, hρdisj⟩ := exists_finPerm_fixing_disjoint (inlPart C)
      (inlPart A \ inlPart C) (inlPart B \ inlPart C) Finset.sdiff_disjoint
    have hfib_fresh : ∀ c : Atom₁, ∃ τ : Equiv.Perm Atom₂,
        (∀ b ∈ fibPart C c, τ b = b) ∧
        Disjoint ((fibPart A c \ fibPart C c).image τ) (fibPart B c \ fibPart C c) := by
      intro c
      obtain ⟨τ, hτC, hτdisj⟩ := exists_finPerm_fixing_disjoint (fibPart C c)
        (fibPart A c \ fibPart C c) (fibPart B c \ fibPart C c) Finset.sdiff_disjoint
      exact ⟨τ.1, hτC, hτdisj⟩
    choose τ hτC hτdisj using hfib_fresh
    let g : RelAut (nestedEqStructure Atom₁ Atom₂) :=
      RelAut.ofWreath ρ.1 fun a => if a ∈ inlPart C then τ a else 1
    refine ⟨g, fun c hc => ?_, Finset.disjoint_left.mpr fun v hv hvB => ?_⟩
    · cases c with
      | inl a =>
        exact congrArg Sum.inl (by
          rw [RelAut.fstPerm_ofWreath]
          exact hρC a (mem_inlPart.mpr hc))
      | inr p =>
        have hp1 : p.1 ∈ inlPart C := fst_mem_inlPart_of_closed hC (mem_inrPart.mpr hc)
        refine congrArg Sum.inr (Prod.ext (hρC p.1 hp1) ?_)
        dsimp only [g]
        rw [RelAut.ofWreath_smul]
        simp only [hp1, ↓reduceIte]
        exact hτC p.1 p.2 (mem_fibPart.mpr hc)
    · obtain ⟨u, huAC, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨huA, huC⟩ := Finset.mem_sdiff.mp huAC
      obtain ⟨hvBm, hvCm⟩ := Finset.mem_sdiff.mp hvB
      cases u with
      | inl a =>
        have haA : a ∈ inlPart A \ inlPart C :=
          Finset.mem_sdiff.mpr ⟨mem_inlPart.mpr huA, fun h => huC (mem_inlPart.mp h)⟩
        have hρa : ρ.1 a ∈ inlPart B \ inlPart C := by
          rw [nestedImag_smul_inl, RelAut.fstPerm_ofWreath] at hvBm hvCm
          exact Finset.mem_sdiff.mpr ⟨mem_inlPart.mpr hvBm, fun h => hvCm (mem_inlPart.mp h)⟩
        exact Finset.disjoint_left.mp hρdisj (Finset.mem_image_of_mem _ haA) hρa
      | inr p =>
        by_cases hp1C : p.1 ∈ inlPart C
        · have hp2A : p.2 ∈ fibPart A p.1 \ fibPart C p.1 :=
            Finset.mem_sdiff.mpr ⟨mem_fibPart.mpr huA, fun h => huC (mem_fibPart.mp h)⟩
          have hρfix : ρ.1 p.1 = p.1 := hρC p.1 hp1C
          have hgp : g • p = (p.1, τ p.1 p.2) := by
            refine Prod.ext hρfix ?_
            change (if p.1 ∈ inlPart C then τ p.1 else 1) p.2 = τ p.1 p.2
            simp [hp1C]
          rw [nestedImag_smul_inr, hgp] at hvBm hvCm
          have hτp2 : τ p.1 p.2 ∈ fibPart B p.1 \ fibPart C p.1 :=
            Finset.mem_sdiff.mpr ⟨mem_fibPart.mpr hvBm, fun h => hvCm (mem_fibPart.mp h)⟩
          exact Finset.disjoint_left.mp (hτdisj p.1) (Finset.mem_image_of_mem _ hp2A) hτp2
        · have hp1A : p.1 ∈ inlPart A \ inlPart C :=
            Finset.mem_sdiff.mpr ⟨fst_mem_inlPart_of_closed hA (mem_inrPart.mpr huA), hp1C⟩
          have hgp1 : (g • p).1 = ρ.1 p.1 := rfl
          have hρp1B : ρ.1 p.1 ∈ inlPart B := by
            rw [← hgp1]
            exact fst_mem_inlPart_of_closed hB (mem_inrPart.mpr hvBm)
          have hρp1_notC : ρ.1 p.1 ∉ inlPart C := fun h =>
            hp1C ((fixingPerm_mem_iff ⟨ρ.1, mem_fixingPerm_iff.mpr hρC⟩ p.1).mp h)
          exact Finset.disjoint_left.mp hρdisj (Finset.mem_image_of_mem _ hp1A)
            (Finset.mem_sdiff.mpr ⟨hρp1B, hρp1_notC⟩)
  exists_fixing_eq_of_agree {B A} hB hA g₁ g₂ hagree := by
    obtain ⟨σ₁, hσ₁B, hσ₁A⟩ := (DclSystem.ofPerm Atom₁).exists_fixing_eq_of_agree
      (B := inlPart B) (A := inlPart A)
      (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
      (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
      (RelAut.fstPerm g₁) (RelAut.fstPerm g₂) fun a ha => by
        have h := hagree (Sum.inl a) (mem_inlPart.mp ha)
        simp only [nestedImag_smul_inl, ← mem_inlPart] at h
        exact ⟨h.1, fun hm => Sum.inl.inj (h.2 hm)⟩
    have hfib_ext : ∀ x : Atom₁, ∃ τ : Equiv.Perm Atom₂,
        (x ∈ inlPart B → ∀ b ∈ fibPart B x, τ b = b) ∧
        ∀ a ∈ inlPart A, RelAut.fstPerm g₁ a = x →
          ∀ b ∈ fibPart A a, τ (RelAut.sndPerm g₁ a b) = RelAut.sndPerm g₂ a b := by
      intro x
      by_cases hxA : ∃ a ∈ inlPart A, RelAut.fstPerm g₁ a = x
      · obtain ⟨a, haA, rfl⟩ := hxA
        let x₁ := RelAut.fstPerm g₁ a
        by_cases hxB : x₁ ∈ inlPart B
        · have hx₂ : RelAut.fstPerm g₂ a = x₁ := by
            have h := hagree (Sum.inl a) (mem_inlPart.mp haA)
            exact (Sum.inl.inj (h.2 (mem_inlPart.mp hxB))).symm
          obtain ⟨τ, hτB, hτA⟩ := (DclSystem.ofPerm Atom₂).exists_fixing_eq_of_agree
            (B := fibPart B x₁) (A := fibPart A a)
            (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
            (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
            (RelAut.sndPerm g₁ a) (RelAut.sndPerm g₂ a) fun b hb => by
              have h := hagree (Sum.inr (a, b)) (mem_fibPart.mp hb)
              have hg₁ : g₁ • (a, b) = (x₁, RelAut.sndPerm g₁ a b) :=
                RelAut.smul_eq_fstPerm_sndPerm g₁ a b
              have hg₂ : g₂ • (a, b) = (x₁, RelAut.sndPerm g₂ a b) := by
                rw [RelAut.smul_eq_fstPerm_sndPerm, hx₂]
              simp only [nestedImag_smul_inr, hg₁, hg₂, ← mem_fibPart] at h
              exact ⟨h.1, fun hm => (Prod.mk.inj (Sum.inr.inj (h.2 hm))).2⟩
          refine ⟨τ, fun _ => hτB, fun a' _ ha' b hb => ?_⟩
          have rfl_a : a' = a := (RelAut.fstPerm g₁).injective ha'
          subst rfl_a
          exact hτA b hb
        · obtain ⟨τ, -, hτA⟩ := (DclSystem.ofPerm Atom₂).exists_fixing_eq_of_agree
            (B := ∅) (A := fibPart A a)
            (fun _ h => absurd h (Finset.notMem_empty _))
            (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
            (RelAut.sndPerm g₁ a) (RelAut.sndPerm g₂ a) fun _ _ =>
              ⟨⟨fun h => absurd h (Finset.notMem_empty _),
                fun h => absurd h (Finset.notMem_empty _)⟩,
               fun h => absurd h (Finset.notMem_empty _)⟩
          refine ⟨τ, fun h => absurd h hxB, fun a' _ ha' b hb => ?_⟩
          have rfl_a : a' = a := (RelAut.fstPerm g₁).injective ha'
          subst rfl_a
          exact hτA b hb
      · exact ⟨1, fun _ _ _ => rfl, fun a ha hEq => absurd ⟨a, ha, hEq⟩ hxA⟩
    choose τ hτB hτA using hfib_ext
    refine ⟨RelAut.ofWreath σ₁ τ, fun u hu => ?_, fun u hu => ?_⟩
    · cases u with
      | inl a =>
        rw [nestedImag_smul_inl, RelAut.fstPerm_ofWreath]
        exact congrArg Sum.inl (hσ₁B a (mem_inlPart.mpr hu))
      | inr p =>
        have hp1 : p.1 ∈ inlPart B := fst_mem_inlPart_of_closed hB (mem_inrPart.mpr hu)
        exact congrArg Sum.inr (Prod.ext (hσ₁B p.1 hp1) (hτB p.1 hp1 p.2 (mem_fibPart.mpr hu)))
    · cases u with
      | inl a =>
        rw [nestedImag_smul_inl, nestedImag_smul_inl, RelAut.fstPerm_ofWreath]
        exact congrArg Sum.inl (hσ₁A a (mem_inlPart.mpr hu))
      | inr p =>
        rcases p with ⟨a, b⟩
        have hp1 : a ∈ inlPart A := fst_mem_inlPart_of_closed hA (mem_inrPart.mpr hu)
        change Sum.inr (RelAut.ofWreath σ₁ τ • (g₁ • (a, b))) = Sum.inr (g₂ • (a, b))
        rw [RelAut.smul_eq_fstPerm_sndPerm g₁ a b,
          RelAut.smul_eq_fstPerm_sndPerm g₂ a b, RelAut.ofWreath_smul]
        exact congrArg Sum.inr
          (Prod.ext (hσ₁A a hp1) (hτA _ a hp1 rfl b (mem_fibPart.mpr hu)))
  univBound N := N + N * N
  exists_universal N := by
    obtain ⟨B₁, -, hB₁card, hB₁univ⟩ := (DclSystem.ofPerm Atom₁).exists_universal N
    obtain ⟨B₂, -, hB₂card, hB₂univ⟩ := (DclSystem.ofPerm Atom₂).exists_universal N
    let S₀ : Finset (NestedImag Atom₁ Atom₂) :=
      B₁.image Sum.inl ∪ (B₁ ×ˢ B₂).image Sum.inr
    refine ⟨S₀, ?_, ?_, fun S hScl hScard => ?_⟩
    · intro u hu w hw
      rcases Finset.mem_union.mp hu with hu₁ | hu₂
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu₁
        rw [Finset.mem_singleton.mp hw]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu₂
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_product.mp hp).1)
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    · calc S₀.card ≤ (B₁.image Sum.inl).card + ((B₁ ×ˢ B₂).image Sum.inr).card :=
            Finset.card_union_le _ _
        _ ≤ B₁.card + (B₁ ×ˢ B₂).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = B₁.card + B₁.card * B₂.card := by rw [Finset.card_product]
        _ ≤ N + N * N := Nat.add_le_add hB₁card (Nat.mul_le_mul hB₁card hB₂card)
    · obtain ⟨σ₁, hσ₁⟩ := hB₁univ (inlPart S)
        (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu) ((card_inlPart_le S).trans hScard)
      have hfib_u : ∀ a : Atom₁, ∃ τ : Equiv.Perm Atom₂,
          (fibPart S a).image (τ • ·) ⊆ B₂ := fun a =>
        hB₂univ (fibPart S a) (fun u hu v hv => Finset.mem_singleton.mp hv ▸ hu)
          ((card_fibPart_le S a).trans hScard)
      choose τ hτ using hfib_u
      refine ⟨RelAut.ofWreath σ₁ τ, fun v hv => ?_⟩
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hv
      cases u with
      | inl a =>
        rw [nestedImag_smul_inl, RelAut.fstPerm_ofWreath]
        exact Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (hσ₁ (Finset.mem_image_of_mem _ (mem_inlPart.mpr huS))))
      | inr p =>
        have hp1 : p.1 ∈ inlPart S := fst_mem_inlPart_of_closed hScl (mem_inrPart.mpr huS)
        rw [nestedImag_smul_inr, RelAut.ofWreath_smul]
        refine Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨?_, ?_⟩))
        · exact hσ₁ (Finset.mem_image_of_mem _ hp1)
        · exact hτ p.1 (Finset.mem_image_of_mem _ (mem_fibPart.mpr huS))

/-- **Real support extraction.** If `Atom₂` is nonempty, every finite imaginary support `S` of `x`
in `NestedImag Atom₁ Atom₂` yields a finite set `P` of atom pairs with `P.card ≤ S.card` that
supports `x`. -/
theorem realSupport_of_supports {X : Type*} [Nonempty Atom₂]
    [MulAction (RelAut (nestedEqStructure Atom₁ Atom₂)) X]
    {S : Finset (NestedImag Atom₁ Atom₂)} {x : X}
    (hsup : MulAction.Supports (RelAut (nestedEqStructure Atom₁ Atom₂))
      (S : Set (NestedImag Atom₁ Atom₂)) x) :
    ∃ P : Finset (Atom₁ × Atom₂), P.card ≤ S.card ∧
      MulAction.Supports (RelAut (nestedEqStructure Atom₁ Atom₂))
        (P : Set (Atom₁ × Atom₂)) x := by
  classical
  let b₀ : Atom₂ := Classical.arbitrary Atom₂
  let orphan : Finset Atom₁ := (inlPart S) \ (inrPart S).image Prod.fst
  let P : Finset (Atom₁ × Atom₂) := inrPart S ∪ orphan.image fun a => (a, b₀)
  have hcard : P.card ≤ S.card := by
    let emb : Atom₁ × Atom₂ → NestedImag Atom₁ Atom₂ := fun p =>
      if Sum.inr p ∈ S then Sum.inr p else Sum.inl p.1
    refine Finset.card_le_card_of_injOn emb (fun p hp => ?_) fun p₁ hp₁ p₂ hp₂ hEq => ?_
    · rcases Finset.mem_union.mp hp with hp₂ | hp₁
      · have hm : Sum.inr p ∈ S := mem_inrPart.mp hp₂
        simp [emb, hm]
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp₁
        by_cases hm : Sum.inr (a, b₀) ∈ S
        · simp [emb, hm]
        · simp only [emb, hm, ↓reduceIte]
          exact mem_inlPart.mp (Finset.mem_sdiff.mp ha).1
    · dsimp only [emb] at hEq
      by_cases h₁ : Sum.inr p₁ ∈ S <;> by_cases h₂ : Sum.inr p₂ ∈ S
      · simp only [h₁, h₂, ↓reduceIte] at hEq
        exact Sum.inr.inj hEq
      · simp only [h₁, h₂, ↓reduceIte, reduceCtorEq] at hEq
      · simp only [h₁, h₂, ↓reduceIte, reduceCtorEq] at hEq
      · simp only [h₁, h₂, ↓reduceIte] at hEq
        have haEq : p₁.1 = p₂.1 := Sum.inl.inj hEq
        have ho₁ : p₁ ∈ orphan.image fun a => (a, b₀) :=
          (Finset.mem_union.mp hp₁).resolve_left (fun h => h₁ (mem_inrPart.mp h))
        have ho₂ : p₂ ∈ orphan.image fun a => (a, b₀) :=
          (Finset.mem_union.mp hp₂).resolve_left (fun h => h₂ (mem_inrPart.mp h))
        obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp ho₁
        obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp ho₂
        exact Prod.ext haEq rfl
  refine ⟨P, hcard, fun g hg => hsup g fun {u} hu => ?_⟩
  cases u with
  | inr p =>
    exact congrArg Sum.inr
      (hg (Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_inrPart.mpr (Finset.mem_coe.mp hu)))))
  | inl a =>
    have ha : a ∈ inlPart S := mem_inlPart.mpr (Finset.mem_coe.mp hu)
    by_cases hex : a ∈ (inrPart S).image Prod.fst
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hex
      have hfix : g • p = p := hg (Finset.mem_coe.mpr (Finset.mem_union_left _ hp))
      have hf := RelAut.fstPerm_apply g p.1 p.2
      rw [Prod.mk.eta, hfix] at hf
      exact congrArg Sum.inl hf
    · have hfix : g • (a, b₀) = (a, b₀) := hg (Finset.mem_coe.mpr
        (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨ha, hex⟩))))
      have hf := RelAut.fstPerm_apply g a b₀
      rw [hfix] at hf
      exact congrArg Sum.inl hf

end ImaginaryAction

/-! ### Configuration orbit bounds and reachable-configuration bounds for nested equality atoms -/

section ConfigAndUniversalBound

/-- If a finite set `P` of atom pairs supports `x`, then `P.image Sum.inr` supports `x` in
`NestedImag Atom₁ Atom₂` (`DecidableEq` on `Atom₁` and `Atom₂`). -/
theorem supports_nestedImag_of_supports_pairs {Atom₁ Atom₂ X : Type*}
    [DecidableEq Atom₁] [DecidableEq Atom₂]
    [MulAction (RelAut (nestedEqStructure Atom₁ Atom₂)) X]
    {P : Finset (Atom₁ × Atom₂)} {x : X}
    (hP : MulAction.Supports (RelAut (nestedEqStructure Atom₁ Atom₂))
      (P : Set (Atom₁ × Atom₂)) x) :
    MulAction.Supports (RelAut (nestedEqStructure Atom₁ Atom₂))
      ((P.image Sum.inr : Finset (NestedImag Atom₁ Atom₂)) : Set (NestedImag Atom₁ Atom₂)) x := by
  intro g hg
  refine hP g fun {p} hp => ?_
  have hEq : (g • (Sum.inr p : NestedImag Atom₁ Atom₂)) = Sum.inr p :=
    hg (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hp)))
  exact Sum.inr.inj hEq

/-- Over any relational structure `M`, the configuration language `L_c` (as a set of `DataWord`s)
is supported under `RelAut M` by the finite set of atoms stored in `c`'s registers. -/
theorem configLang_supported_relAut {Sig : ℕ → Type*} {Atom S Q : Type*} [DecidableEq Atom]
    {M : RelStructure Sig Atom} {r : ℕ} (A : RegisterAutomaton M S Q r) (c : Config Q Atom r) :
    MulAction.Supports (RelAut M) (c.atoms : Set Atom) (DataWord.ofLang (A.configLang c)) := by
  intro g hg
  have hfix : g • c = c := by
    refine Config.ext rfl (funext fun i => ?_)
    change Option.map (g • ·) (c.regs i) = c.regs i
    cases hci : c.regs i with
    | none => rfl
    | some a =>
      have ha : a ∈ c.atoms := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hci]⟩
      exact congrArg some (hg ha)
  have h1 : A.configLang (g • c) = actLang g (A.configLang c) := A.configLang_smul g c
  rw [hfix] at h1
  rw [DataWord.smul_ofLang]
  exact congrArg DataWord.ofLang h1.symm

/-- Data words over `(Atom₁ × Atom₂)` form a `DclNominalSet` over `NestedImag Atom₁ Atom₂`. -/
instance instDclNominalDataWordNested {Atom₁ Atom₂ S : Type*} :
    DclNominalSet (RelAut (nestedEqStructure Atom₁ Atom₂)) (NestedImag Atom₁ Atom₂)
      (DataWord S (Atom₁ × Atom₂)) where
  finiteSupport w := by
    classical
    refine ⟨(wordAtoms w.toList).image Sum.inr,
      supports_nestedImag_of_supports_pairs fun g hg => DataWord.ext ?_⟩
    exact actWord_eq_self_of_fix_wordAtoms fun a ha => hg ha

/-- **Configuration orbit bound over nested equality atoms.** For finite `Q` and infinite `Atom₁`,
`Atom₂`, `Config Q (Atom₁ × Atom₂) r` has at most `Nat.card Q * (r * r + 1) ^ r` orbits under
`RelAut (nestedEqStructure Atom₁ Atom₂)`. -/
theorem hasAtMostOrbits_config_nestedEq (Q Atom₁ Atom₂ : Type*) [Finite Q]
    [Infinite Atom₁] [Infinite Atom₂] (r : ℕ) :
    HasAtMostOrbits (RelAut (nestedEqStructure Atom₁ Atom₂))
      (Set.univ : Set (Config Q (Atom₁ × Atom₂) r)) (Nat.card Q * (r * r + 1) ^ r) := by
  classical
  let _ := Fintype.ofFinite Q
  obtain ⟨B₁, -, hB₁card⟩ := (Set.infinite_univ (α := Atom₁)).exists_subset_card_eq r
  obtain ⟨B₂, -, hB₂card⟩ := (Set.infinite_univ (α := Atom₂)).exists_subset_card_eq r
  let P₀ : Finset (Atom₁ × Atom₂) := B₁ ×ˢ B₂
  have hP₀card : P₀.card = r * r := by rw [Finset.card_product, hB₁card, hB₂card]
  let Tup := Q × (Fin r → Option ↥P₀)
  let toCfg : Tup → Config Q (Atom₁ × Atom₂) r :=
    fun ⟨q, f⟩ => ⟨q, fun i => (f i).map Subtype.val⟩
  let reps : Finset (Config Q (Atom₁ × Atom₂) r) := Finset.univ.image toCfg
  refine ⟨reps, ?_, fun _ _ => Set.mem_univ _, fun c _ => ?_⟩
  · calc reps.card ≤ (Finset.univ : Finset Tup).card := Finset.card_image_le
      _ = Fintype.card Tup := Finset.card_univ
      _ = Fintype.card Q * (P₀.card + 1) ^ r := by
          simp [Tup, Fintype.card_prod, Fintype.card_pi, Fintype.card_option]
      _ = Nat.card Q * (r * r + 1) ^ r := by rw [Nat.card_eq_fintype_card, hP₀card]
  · let S₁ : Finset Atom₁ := c.atoms.image Prod.fst
    have hS₁card : S₁.card ≤ r := Finset.card_image_le.trans c.card_atoms_le
    have hmap₁ : ∃ σ₁ : Equiv.Perm Atom₁, S₁.image (σ₁ • ·) ⊆ B₁ := by
      obtain ⟨T₁, hT₁sub, hT₁card⟩ := Finset.exists_subset_card_eq (hS₁card.trans_eq hB₁card.symm)
      obtain ⟨e⟩ := (⟨Fintype.equivOfCardEq (by simp [hT₁card])⟩ : Nonempty (↥S₁ ≃ ↥T₁))
      let f : Atom₁ → Atom₁ := fun a => if ha : a ∈ S₁ then (e ⟨a, ha⟩).1 else a
      have hfinj : Set.InjOn f (S₁ : Set Atom₁) := fun a₁ ha₁ a₂ ha₂ hEq => by
        have ha₁' : a₁ ∈ S₁ := ha₁; have ha₂' : a₂ ∈ S₁ := ha₂
        simp only [f, ha₁', ha₂', ↓reduceDIte] at hEq
        exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
      obtain ⟨π, -, hπ⟩ := exists_finPerm_fixing_of_injOn (C := ∅)
        (Finset.disjoint_empty_right S₁) hfinj (fun _ _ => Finset.notMem_empty _)
      refine ⟨π.1, fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      change π • a ∈ B₁
      rw [hπ a ha]
      have hfa : f a = (e ⟨a, ha⟩).1 := by simp [f, ha]
      rw [hfa]
      exact hT₁sub (e ⟨a, ha⟩).2
    obtain ⟨σ₁, hσ₁⟩ := hmap₁
    have hfib : ∀ a : Atom₁, ∃ τ : Equiv.Perm Atom₂,
        ((c.atoms.filter fun p => p.1 = a).image Prod.snd).image (τ • ·) ⊆ B₂ := by
      intro a
      let F₂ := (c.atoms.filter fun p => p.1 = a).image Prod.snd
      have hF₂ : F₂.card ≤ r :=
        (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans c.card_atoms_le
      obtain ⟨T₂, hT₂sub, hT₂card⟩ := Finset.exists_subset_card_eq (hF₂.trans_eq hB₂card.symm)
      obtain ⟨e⟩ := (⟨Fintype.equivOfCardEq (by simp [hT₂card])⟩ : Nonempty (↥F₂ ≃ ↥T₂))
      let f : Atom₂ → Atom₂ := fun b => if hb : b ∈ F₂ then (e ⟨b, hb⟩).1 else b
      have hfinj : Set.InjOn f (F₂ : Set Atom₂) := fun b₁ hb₁ b₂ hb₂ hEq => by
        have hb₁' : b₁ ∈ F₂ := hb₁; have hb₂' : b₂ ∈ F₂ := hb₂
        simp only [f, hb₁', hb₂', ↓reduceDIte] at hEq
        exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
      obtain ⟨π, -, hπ⟩ := exists_finPerm_fixing_of_injOn (C := ∅)
        (Finset.disjoint_empty_right F₂) hfinj (fun _ _ => Finset.notMem_empty _)
      refine ⟨π.1, fun b' hb' => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      have hbF₂ : b ∈ F₂ := hb
      change π • b ∈ B₂
      rw [hπ b hbF₂]
      have hfb : f b = (e ⟨b, hbF₂⟩).1 := by simp [f, hbF₂]
      rw [hfb]
      exact hT₂sub (e ⟨b, hbF₂⟩).2
    choose τ hτ using hfib
    let g : RelAut (nestedEqStructure Atom₁ Atom₂) := RelAut.ofWreath σ₁ τ
    have hgc : ∀ i : Fin r, ∀ p, (g • c).regs i = some p → p ∈ P₀ := by
      intro i p hp
      change (c.regs i).map (g • ·) = some p at hp
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
      have hqmem : q ∈ c.atoms := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hq]⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact hσ₁ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hqmem))
      · exact hτ q.1 (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqmem, rfl⟩)))
    let tup : Tup := (c.state, fun i =>
      match h : (g • c).regs i with
      | none => none
      | some p => some ⟨p, hgc i p h⟩)
    have htup : toCfg tup = g • c := by
      refine Config.ext rfl (funext fun i => ?_)
      dsimp only [toCfg, tup]
      split <;> simp_all
    exact ⟨g • c, Finset.mem_image.mpr ⟨tup, Finset.mem_univ _, htup⟩, g⁻¹, inv_smul_smul g c⟩

/-- Configuration language of `c` packaged as a `DclFSSet` over `NestedImag Atom₁ Atom₂`. -/
def configNestedFSSet {Atom₁ Atom₂ S Q : Type*} [DecidableEq Atom₁] [DecidableEq Atom₂] {r : ℕ}
    (A : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q r)
    (c : Config Q (Atom₁ × Atom₂) r) :
    DclFSSet (RelAut (nestedEqStructure Atom₁ Atom₂)) (NestedImag Atom₁ Atom₂)
      (DataWord S (Atom₁ × Atom₂)) where
  carrier := DataWord.ofLang (A.configLang c)
  finiteSupport := ⟨c.atoms.image Sum.inr,
    supports_nestedImag_of_supports_pairs (configLang_supported_relAut A c)⟩

theorem configNestedFSSet_smul {Atom₁ Atom₂ S Q : Type*} [DecidableEq Atom₁] [DecidableEq Atom₂]
    {r : ℕ} (A : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q r)
    (g : RelAut (nestedEqStructure Atom₁ Atom₂)) (c : Config Q (Atom₁ × Atom₂) r) :
    configNestedFSSet A (g • c) = g • configNestedFSSet A c := by
  ext w
  change w ∈ DataWord.ofLang (A.configLang (g • c)) ↔
    w ∈ g • DataWord.ofLang (A.configLang c)
  rw [A.configLang_smul g c, DataWord.smul_ofLang]

theorem card_dclSupp_configNestedFSSet_le {Atom₁ Atom₂ S Q : Type*}
    [Infinite Atom₁] [Infinite Atom₂] [DecidableEq Atom₁] [DecidableEq Atom₂] {r : ℕ}
    (A : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q r)
    (c : Config Q (Atom₁ × Atom₂) r) :
    ((dclSystem_nestedEq Atom₁ Atom₂).dclSupp (configNestedFSSet A c)).card ≤ 2 * r := by
  let sys := dclSystem_nestedEq Atom₁ Atom₂
  let S₀ : Finset (NestedImag Atom₁ Atom₂) := c.atoms.image Sum.inr
  have hsup : MulAction.Supports (RelAut (nestedEqStructure Atom₁ Atom₂))
      (S₀ : Set (NestedImag Atom₁ Atom₂)) (configNestedFSSet A c) :=
    DclFSSet.supports_iff_carrier.mpr
      (supports_nestedImag_of_supports_pairs (configLang_supported_relAut A c))
  have hsub := sys.dclSupp_subset_closure hsup
  have hsum : (∑ _u ∈ S₀, 2) = S₀.card * 2 := by
    rw [Finset.sum_const, smul_eq_mul]
  calc (sys.dclSupp (configNestedFSSet A c)).card
      ≤ (sys.closure S₀).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S₀, (nestedDcl u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S₀, 2 := Finset.sum_le_sum fun u hu => by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.card_insert_le _ _
    _ = S₀.card * 2 := hsum
    _ ≤ c.atoms.card * 2 := Nat.mul_le_mul_right 2 Finset.card_image_le
    _ ≤ r * 2 := Nat.mul_le_mul_right 2 c.card_atoms_le
    _ = 2 * r := Nat.mul_comm r 2

/-- Numerical bound for a universal unambiguous automaton over two infinite nested equality sorts
with $n$ states and $r$ registers: after any fixed word, at most this many reachable configurations
have nonempty continuation language. -/
def nestedUniversalBoundNum (nQ r : ℕ) : ℕ :=
  dclPartitionSizeBound (fun N => N + N * N) (nQ * (r * r + 1) ^ r) (2 * r)

/-- The same per-word bound, evaluated at the cardinality of the finite state type and the register
count, for a universal unambiguous automaton over two infinite nested equality sorts. -/
noncomputable def nestedUniversalBound (Q : Type*) [Finite Q] (r : ℕ) : ℕ :=
  nestedUniversalBoundNum (Nat.card Q) r

/-- **Reachable-configuration bound over nested equality atoms** (multi-register automata over
`(Atom₁ × Atom₂, =₁, =)`, building on Klin, Lasota and Toruńczyk, FoSSaCS 2021): let `Atom₁` and
`Atom₂` be infinite and `Q` finite. If the `r`-register automaton `A` is unambiguous and accepts
every word, then for every word `w`, any finite set `Y` consisting exactly of the configurations
reachable along `w` with nonempty configuration language has `Y.card ≤ nestedUniversalBound Q r`. -/
theorem card_le_of_nonemptyReachable_nestedEq {Atom₁ Atom₂ S Q : Type*}
    [Infinite Atom₁] [Infinite Atom₂] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q r)
    (hURA : A.IsUnambiguous) (hUniv : A.language = Set.univ)
    (w : List (S × (Atom₁ × Atom₂))) (Y : Finset (Config Q (Atom₁ × Atom₂) r))
    (hY : ∀ c, c ∈ Y ↔ c ∈ A.reachable w ∧
      (A.configLang c : Set (List (S × (Atom₁ × Atom₂)))).Nonempty) :
    Y.card ≤ nestedUniversalBound Q r := by
  classical
  let sys := dclSystem_nestedEq Atom₁ Atom₂
  let l : ℕ := Nat.card Q * (r * r + 1) ^ r
  let ℱ : Set (DclFSSet (RelAut (nestedEqStructure Atom₁ Atom₂))
      (NestedImag Atom₁ Atom₂) (DataWord S (Atom₁ × Atom₂))) :=
    Set.range (configNestedFSSet A)
  have hℱinv : ∀ g : RelAut (nestedEqStructure Atom₁ Atom₂), ∀ {F}, F ∈ ℱ → g • F ∈ ℱ := by
    rintro g _ ⟨c, rfl⟩
    exact ⟨g • c, configNestedFSSet_smul A g c⟩
  have hℱorb : HasAtMostOrbits (RelAut (nestedEqStructure Atom₁ Atom₂)) ℱ l := by
    simpa [ℱ, Set.image_univ] using
      (hasAtMostOrbits_config_nestedEq Q Atom₁ Atom₂ r).image (configNestedFSSet_smul A)
  have hℱdim : ∀ F ∈ ℱ, (sys.dclSupp F).card ≤ 2 * r := by
    rintro _ ⟨c, rfl⟩
    exact card_dclSupp_configNestedFSSet_le A c
  let P := Y.image (configNestedFSSet A)
  have hinjOn : Set.InjOn (configNestedFSSet A) (Y : Set (Config Q (Atom₁ × Atom₂) r)) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    by_contra hne
    obtain ⟨hr₁, u, hu⟩ := (hY c₁).mp hc₁
    have hr₂ := ((hY c₂).mp hc₂).1
    have hdisj := configLang_disjoint_of_isUnambiguous hURA hr₁ hr₂ hne
    have hu₂ : u ∈ (A.configLang c₂ : Set (List (S × (Atom₁ × Atom₂)))) :=
      (congrArg (fun K => (⟨u⟩ : DataWord S (Atom₁ × Atom₂)) ∈ K)
        (congrArg DclFSSet.carrier hEq)).mp hu
    exact Set.disjoint_left.mp hdisj hu hu₂
  have hPcard : P.card = Y.card := Finset.card_image_of_injOn hinjOn
  have hPsub :
      (↑P : Set (DclFSSet (RelAut (nestedEqStructure Atom₁ Atom₂))
        (NestedImag Atom₁ Atom₂) (DataWord S (Atom₁ × Atom₂)))) ⊆ ℱ := by
    intro F hF
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact ⟨c, rfl⟩
  have hPne : ∀ F ∈ P, F.carrier.Nonempty := by
    intro F hF
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨u, hu⟩ := ((hY c).mp hc).2
    exact ⟨⟨u⟩, hu⟩
  have hPdisj :
      (↑P : Set (DclFSSet (RelAut (nestedEqStructure Atom₁ Atom₂))
        (NestedImag Atom₁ Atom₂) (DataWord S (Atom₁ × Atom₂)))).PairwiseDisjoint
        DclFSSet.carrier := by
    intro F₁ hF₁ F₂ hF₂ hne
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hF₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hF₂
    have hcne : c₁ ≠ c₂ := fun h => hne (congrArg (configNestedFSSet A) h)
    have hdisj := configLang_disjoint_of_isUnambiguous hURA ((hY c₁).mp hc₁).1
      ((hY c₂).mp hc₂).1 hcne
    change Disjoint (configNestedFSSet A c₁).carrier (configNestedFSSet A c₂).carrier
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp hdisj hx₁ hx₂
  have hPcov : (⋃ F ∈ P, F.carrier) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have hmem : x.toList ∈ A.language.leftQuotient w := by
      rw [Language.mem_leftQuotient, hUniv]; exact Set.mem_univ _
    have hq := congrArg (x.toList ∈ ·) (A.leftQuotient_language w)
    change (x.toList ∈ A.language.leftQuotient w) =
      (x.toList ∈ ⋃ c ∈ A.reachable w,
        (A.configLang c : Set (List (S × (Atom₁ × Atom₂))))) at hq
    rw [hq] at hmem
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion₂.mpr ⟨configNestedFSSet A c,
      Finset.mem_image_of_mem _ ((hY c).mpr ⟨hc, ⟨_, hxc⟩⟩), hxc⟩
  rw [← hPcard]
  exact sys.card_le_of_isFinitePartition hℱinv hℱorb hℱdim hPsub hPne hPdisj hPcov

end ConfigAndUniversalBound

end Cslib.Automata.Register
