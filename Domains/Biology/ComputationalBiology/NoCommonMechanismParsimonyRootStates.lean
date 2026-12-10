/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
import all Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Maximum-likelihood and maximum-parsimony root-state estimates

This module defines, for a graph whose vertices carry the taxa, a character $\chi$ with $r$
states and a vertex $\rho$: the likelihood of a state $\alpha$ at $\rho$ in the fully symmetric
model, the maximum-likelihood estimate of the state at $\rho$ (the states whose likelihood,
maximized over the parameter box, is largest) and the maximum-parsimony estimate (the states
taken at $\rho$ by the extensions of $\chi$ with the fewest changes). It proves Theorem 6 of
Tuffley and Steel: for $r \ge 2$, at the root of a rooted phylogenetic tree, a leaf root
included, the two estimates agree.

## Main results

* `mlRootStates_eq_mpRootStates`: for $r \ge 2$ states, at the root of a rooted phylogenetic
  tree the maximum-likelihood and maximum-parsimony estimates of the root state agree.

## Implementation notes

The definitions keep the names, the namespace and the docstrings they had as wanted statements,
and the statement of `mlRootStates_eq_mpRootStates` is unchanged. The proof is derived here. Add
to the taxa one more taxon at $\rho$ and give it the state $\alpha$: the extensions of this
augmented character are the extensions of $\chi$ that take the state $\alpha$ at $\rho$, so the
likelihood of $\alpha$ at $\rho$ is $r$ times the probability of the augmented character. If
some extension of $\chi$ takes the state $\alpha$ at $\rho$, the bound of Theorem 1 in
`NoCommonMechanismParsimonyIsGreatestCharProbRooted` (its private `box_upper`, which holds for
any labelling of a tree) and its corner parameters (`extProb_minimizer_corner`) show that the
maximum over the box of the likelihood of $\alpha$ is $r^{-l_\alpha}$, where $l_\alpha$ is the
least number of changes of an extension of $\chi$ taking the state $\alpha$ at $\rho$;
otherwise the likelihood of $\alpha$ is $0$ for every parameter. As $r > 1$, the
maximum-likelihood states are those whose $l_\alpha$ is least, and that least value is the
length of $\chi$: they are the states taken at $\rho$ by the extensions of $\chi$ with the
fewest changes. The private lemmas of the Theorem 1 module are used through `import all`. The
argument uses only that the graph is a tree and that distinct taxa have distinct leaves.

## References

* C. Tuffley and M. Steel, "Links between maximum likelihood and maximum parsimony under a simple
  model of site substitution", Bulletin of Mathematical Biology 59 (1997) 581–607,
  doi:10.1007/BF02459467, Theorem 6 (not read).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

section Model

variable {X S V : Type} [Fintype S] [Fintype V] (G : SimpleGraph V) (ℓ : X → V)

open Classical in
/-- The likelihood of the root state `α` at the vertex `ρ` (equation (43)):
`P[χ | χ̂(ρ) = α, T, p] = r ∑_{χ̂ extends χ, χ̂(ρ) = α} P[χ̂ | T, p]`. -/
noncomputable def rootStateLik (ρ : V) (p : Sym2 V → ℝ) (χ : X → S) (α : S) : ℝ :=
  Fintype.card S * ∑ σ ∈ Finset.univ.filter (fun σ => IsExtension ℓ χ σ ∧ σ ρ = α),
    extProb G p σ

open Classical in
/-- The **maximum-likelihood root-state estimate** at `ρ`: the states whose likelihood,
maximized over the parameter box, is largest. -/
noncomputable def mlRootStates (ρ : V) (χ : X → S) : Set S :=
  {α | ∀ β, sSup {L | ∃ p, InBox (S := S) G p ∧ L = rootStateLik G ℓ ρ p χ β} ≤
    sSup {L | ∃ p, InBox (S := S) G p ∧ L = rootStateLik G ℓ ρ p χ α}}

open Classical in
/-- The **maximum-parsimony root-state estimate** at `ρ`: the states taken at `ρ` by some
minimal extension. -/
def mpRootStates (ρ : V) (χ : X → S) : Set S :=
  {α | ∃ σ : V → S, IsExtension ℓ χ σ ∧ changeNumber G σ = charLength G ℓ χ ∧ σ ρ = α}

end Model

section RootStates

variable {X S V : Type}

/-- The labelling `ℓ` with one more taxon, `none`, at the vertex `ρ`. -/
private def rootLabel (ℓ : X → V) (ρ : V) : Option X → V := fun o => o.elim ρ ℓ

/-- The character `χ` with the state `α` at the taxon `none`. -/
private def rootChar (χ : X → S) (α : S) : Option X → S := fun o => o.elim α χ

private theorem isExtension_rootChar (ℓ : X → V) (ρ : V) (χ : X → S) (α : S) (σ : V → S) :
    IsExtension (rootLabel ℓ ρ) (rootChar χ α) σ ↔ IsExtension ℓ χ σ ∧ σ ρ = α := by
  constructor
  · intro h
    exact ⟨fun x => h (some x), h none⟩
  · rintro ⟨h, hρ⟩ o
    cases o with
    | none => exact hρ
    | some x => exact h x

variable [Fintype S] [Fintype V] (G : SimpleGraph V)

open Classical in
private theorem rootStateLik_eq_charProb (ℓ : X → V) (ρ : V) (p : Sym2 V → ℝ) (χ : X → S)
    (α : S) :
    rootStateLik G ℓ ρ p χ α = Fintype.card S * charProb G (rootLabel ℓ ρ) p (rootChar χ α) := by
  unfold rootStateLik charProb
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext σ
  simp [isExtension_rootChar]

omit [Fintype S] in
private theorem exists_rootChar_minimizer (ℓ : X → V) (ρ : V) (χ : X → S) (α : S)
    (h : ∃ σ, IsExtension ℓ χ σ ∧ σ ρ = α) :
    ∃ σ, IsExtension (rootLabel ℓ ρ) (rootChar χ α) σ ∧
      changeNumber G σ = charLength G (rootLabel ℓ ρ) (rootChar χ α) := by
  obtain ⟨σ, hσ, hρ⟩ := h
  exact Nat.sInf_mem (s := {c | ∃ τ : V → S, IsExtension (rootLabel ℓ ρ) (rootChar χ α) τ ∧
    changeNumber G τ = c}) ⟨changeNumber G σ, σ, (isExtension_rootChar ℓ ρ χ α σ).2 ⟨hσ, hρ⟩, rfl⟩

omit [Fintype S] in
private theorem charLength_le_rootLength (ℓ : X → V) (ρ : V) (χ : X → S) (α : S)
    (h : ∃ σ, IsExtension ℓ χ σ ∧ σ ρ = α) :
    charLength G ℓ χ ≤ charLength G (rootLabel ℓ ρ) (rootChar χ α) := by
  obtain ⟨σ, hσ, hmin⟩ := exists_rootChar_minimizer G ℓ ρ χ α h
  rw [← hmin]
  exact charLength_le G ℓ χ σ ((isExtension_rootChar ℓ ρ χ α σ).1 hσ).1

omit [Fintype S] in
private theorem rootLength_le (ℓ : X → V) (ρ : V) (χ : X → S) (σ : V → S)
    (hσ : IsExtension ℓ χ σ) :
    charLength G (rootLabel ℓ ρ) (rootChar χ (σ ρ)) ≤ changeNumber G σ :=
  charLength_le G _ _ σ ((isExtension_rootChar ℓ ρ χ (σ ρ) σ).2 ⟨hσ, rfl⟩)

omit [Fintype S] in
private theorem mem_mpRootStates_iff (ℓ : X → V) (ρ : V) (χ : X → S) (α : S) :
    α ∈ mpRootStates G ℓ ρ χ ↔ (∃ σ, IsExtension ℓ χ σ ∧ σ ρ = α) ∧
      charLength G (rootLabel ℓ ρ) (rootChar χ α) = charLength G ℓ χ := by
  constructor
  · rintro ⟨σ, hσ, hch, rfl⟩
    have hcons : ∃ τ, IsExtension ℓ χ τ ∧ τ ρ = σ ρ := ⟨σ, hσ, rfl⟩
    exact ⟨hcons, le_antisymm ((rootLength_le G ℓ ρ χ σ hσ).trans hch.le)
      (charLength_le_rootLength G ℓ ρ χ (σ ρ) hcons)⟩
  · rintro ⟨hcons, heq⟩
    obtain ⟨σ, hσ, hmin⟩ := exists_rootChar_minimizer G ℓ ρ χ α hcons
    obtain ⟨hσ', hρ⟩ := (isExtension_rootChar ℓ ρ χ α σ).1 hσ
    exact ⟨σ, hσ', hmin.trans heq, hρ⟩

omit [Fintype V] in
private theorem inBox_zero (hS : 2 ≤ Fintype.card S) : InBox (S := S) G 0 := by
  intro e _
  exact ⟨le_rfl, div_nonneg (card_sub_one_pos hS).le (card_pos hS).le⟩

private theorem isGreatest_rootStateLik_of_not (hS : 2 ≤ Fintype.card S) (ℓ : X → V) (ρ : V)
    (χ : X → S) (α : S) (h : ¬∃ σ, IsExtension ℓ χ σ ∧ σ ρ = α) :
    IsGreatest {L | ∃ p, InBox (S := S) G p ∧ L = rootStateLik G ℓ ρ p χ α} 0 := by
  classical
  have h0 : ∀ p, rootStateLik G ℓ ρ p χ α = 0 := by
    intro p
    unfold rootStateLik
    rw [Finset.sum_eq_zero, mul_zero]
    intro σ hσ
    exact absurd ⟨σ, (Finset.mem_filter.1 hσ).2⟩ h
  refine ⟨⟨0, inBox_zero G hS, (h0 0).symm⟩, ?_⟩
  rintro L ⟨p, -, rfl⟩
  exact (h0 p).le

private theorem isGreatest_rootStateLik (hS : 2 ≤ Fintype.card S) (hG : G.IsTree) (ℓ : X → V)
    (ρ : V) (χ : X → S) (α : S) (h : ∃ σ, IsExtension ℓ χ σ ∧ σ ρ = α) :
    IsGreatest {L | ∃ p, InBox (S := S) G p ∧ L = rootStateLik G ℓ ρ p χ α}
      (((Fintype.card S : ℝ) ^ charLength G (rootLabel ℓ ρ) (rootChar χ α))⁻¹) := by
  classical
  obtain ⟨σ, hσ, hmin⟩ := exists_rootChar_minimizer G ℓ ρ χ α h
  have hr : (Fintype.card S : ℝ) ≠ 0 := (card_pos hS).ne'
  have hval : (Fintype.card S : ℝ) *
      ((Fintype.card S : ℝ) ^ (charLength G (rootLabel ℓ ρ) (rootChar χ α) + 1))⁻¹ =
      ((Fintype.card S : ℝ) ^ charLength G (rootLabel ℓ ρ) (rootChar χ α))⁻¹ := by
    rw [pow_succ]
    field_simp
  have hupper : ∀ p, InBox (S := S) G p → charProb G (rootLabel ℓ ρ) p (rootChar χ α) ≤
      ((Fintype.card S : ℝ) ^ (charLength G (rootLabel ℓ ρ) (rootChar χ α) + 1))⁻¹ :=
    fun p hp => box_upper hS G hG (rootLabel ℓ ρ) (rootChar χ α) p hp
  let p : Sym2 V → ℝ := fun e =>
    if Changed σ e then ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0
  have hp : InBox (S := S) G p := by
    intro e _
    have hnonneg := div_nonneg (card_sub_one_pos hS).le (card_pos hS).le
    dsimp [p]
    split_ifs <;> simp_all
  have hlower :
      ((Fintype.card S : ℝ) ^ (charLength G (rootLabel ℓ ρ) (rootChar χ α) + 1))⁻¹ ≤
        charProb G (rootLabel ℓ ρ) p (rootChar χ α) := by
    rw [← hmin, ← extProb_minimizer_corner hS G σ]
    exact Finset.single_le_sum (fun τ _ => extProb_nonneg hS G p hp τ) (by simp [hσ])
  refine ⟨⟨p, hp, ?_⟩, ?_⟩
  · rw [rootStateLik_eq_charProb, le_antisymm (hupper p hp) hlower, hval]
  · rintro L ⟨q, hq, rfl⟩
    rw [rootStateLik_eq_charProb, ← hval]
    exact mul_le_mul_of_nonneg_left (hupper q hq) (Nat.cast_nonneg _)

private theorem mem_mlRootStates_iff (hS : 2 ≤ Fintype.card S) (hG : G.IsTree) (ℓ : X → V)
    (hℓ : Function.Injective ℓ) (ρ : V) (χ : X → S) (α : S) :
    α ∈ mlRootStates G ℓ ρ χ ↔ (∃ σ, IsExtension ℓ χ σ ∧ σ ρ = α) ∧
      charLength G (rootLabel ℓ ρ) (rootChar χ α) = charLength G ℓ χ := by
  classical
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hr : (1 : ℝ) < Fintype.card S := by
    have h2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS
    linarith
  have hval : ∀ β, (∃ σ, IsExtension ℓ χ σ ∧ σ ρ = β) →
      sSup {L | ∃ p, InBox (S := S) G p ∧ L = rootStateLik G ℓ ρ p χ β} =
        ((Fintype.card S : ℝ) ^ charLength G (rootLabel ℓ ρ) (rootChar χ β))⁻¹ :=
    fun β h => (isGreatest_rootStateLik G hS hG ℓ ρ χ β h).csSup_eq
  have hval0 : ∀ β, ¬(∃ σ, IsExtension ℓ χ σ ∧ σ ρ = β) →
      sSup {L | ∃ p, InBox (S := S) G p ∧ L = rootStateLik G ℓ ρ p χ β} = 0 :=
    fun β h => (isGreatest_rootStateLik_of_not G hS ℓ ρ χ β h).csSup_eq
  have hpos : ∀ n : ℕ, 0 < ((Fintype.card S : ℝ) ^ n)⁻¹ := fun n => by positivity
  have hle : ∀ m n : ℕ,
      ((Fintype.card S : ℝ) ^ m)⁻¹ ≤ ((Fintype.card S : ℝ) ^ n)⁻¹ ↔ n ≤ m := by
    intro m n
    rw [inv_le_inv₀ (by positivity) (by positivity), pow_le_pow_iff_right₀ hr]
  obtain ⟨σ₀, hσ₀, hmin₀⟩ := exists_minimizer G ℓ hℓ χ
  have hcons₀ : ∃ σ, IsExtension ℓ χ σ ∧ σ ρ = σ₀ ρ := ⟨σ₀, hσ₀, rfl⟩
  have hl₀ : charLength G (rootLabel ℓ ρ) (rootChar χ (σ₀ ρ)) = charLength G ℓ χ :=
    le_antisymm ((rootLength_le G ℓ ρ χ σ₀ hσ₀).trans hmin₀.le)
      (charLength_le_rootLength G ℓ ρ χ _ hcons₀)
  change (∀ β, sSup {L | ∃ p, InBox (S := S) G p ∧ L = rootStateLik G ℓ ρ p χ β} ≤
    sSup {L | ∃ p, InBox (S := S) G p ∧ L = rootStateLik G ℓ ρ p χ α}) ↔ _
  constructor
  · intro hα
    have h₁ := hα (σ₀ ρ)
    rw [hval _ hcons₀] at h₁
    by_cases hcons : ∃ σ, IsExtension ℓ χ σ ∧ σ ρ = α
    · rw [hval _ hcons, hle] at h₁
      exact ⟨hcons, le_antisymm (h₁.trans hl₀.le) (charLength_le_rootLength G ℓ ρ χ α hcons)⟩
    · rw [hval0 _ hcons] at h₁
      exact absurd h₁ (not_le.mpr (hpos _))
  · rintro ⟨hcons, heq⟩ β
    rw [hval _ hcons]
    by_cases hβ : ∃ σ, IsExtension ℓ χ σ ∧ σ ρ = β
    · rw [hval _ hβ, hle, heq]
      exact charLength_le_rootLength G ℓ ρ χ β hβ
    · rw [hval0 _ hβ]
      exact (hpos _).le

end RootStates

variable {X S : Type} [Fintype S]

/-- **Maximum-likelihood and maximum-parsimony root states coincide**: under the fully symmetric
model with at least two states, at every root of a rooted phylogenetic tree (a leaf included), the
maximum-likelihood and maximum-parsimony estimates of the root state agree.

Source: Tuffley and Steel (1997). -/
public theorem mlRootStates_eq_mpRootStates (hS : 2 ≤ Fintype.card S)
    (T : RootedPhyloTree X) (χ : X → S) :
    mlRootStates T.G T.label T.root χ = mpRootStates T.G T.label T.root χ := by
  ext α
  rw [mem_mlRootStates_iff T.G hS T.isTree T.label T.label_injective T.root χ α,
    mem_mpRootStates_iff T.G T.label T.root χ α]

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
