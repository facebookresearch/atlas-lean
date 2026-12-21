/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # What stationary joint play reveals about correlated execution errors -/

@[expose] public section
namespace MathlibExt.GameTheory.ReciprocityErrorSplit

/-- **One round of agreement-based repair with correlated mistakes.** After agreement
both intend to cooperate; after disagreement both intend to defect. Each action flips
with marginal probability $e$ and both flip with probability $t$. A specified one-sided
flip thus has probability $e-t$. Errors are independent of the past, not necessarily
of one another. An outcome law lists mutual cooperation, the two disagreements, and
mutual defection in that order. The update separates mass by the preceding agreement.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.2, p. 130, specifies a rule
responding to the previous play. The agreement repair and error channel are defined here. -/
def step (e t : ℝ) (P : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let a := P 0 + P 3; let b := P 1 + P 2; let h := 1 - 2 * e + t
  ![a * h + b * t, (a + b) * (e - t), (a + b) * (e - t), a * t + b * h]

/-- **Finite-time mixing does not guarantee that the error rates can be identified.**
Let $0<e<1/2$ and $0≤t≤e$. After two rounds every initial distribution has the unique
stationary law. Write $u=e-t$. Each disagreement has mass $u$, and mutual cooperation
has mass $1-e-3u+4eu$. Two admissible mechanisms produce identical long-run observations
exactly when their $u$ values agree and either the marginal errors agree or $u=1/4$.
On that exceptional line the four outcomes are equiprobable. At fixed $e$, increasing
the frequency of simultaneous flips strictly increases stationary mutual cooperation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.2, p. 130, concerns responses
to observed actions. The two-round reset and the observational equivalence are proved here. -/
theorem identify (e t : ℝ) (error : e ∈ Set.Ioo 0 (1 / 2)) (joint : t ∈ Set.Icc 0 e) :
    let prob := fun P : Fin 4 → ℝ => (∀ i, 0 ≤ P i) ∧ P 0 + P 1 + P 2 + P 3=1
    let law := fun f v : ℝ => let u := f - v; let c := 1 - f - 3 * u + 4 * f * u
      (![c, u, u, 1 - 2 * u - c] : Fin 4 → ℝ)
    prob (law e t) ∧ (∀ P, prob P → step e t (step e t P)=law e t) ∧
      (∀ P, prob P → (step e t P=P ↔ P=law e t)) ∧
      (∀ f v, f ∈ Set.Ioo 0 (1 / 2) → v ∈ Set.Icc 0 f →
        (law e t=law f v ↔ e - t=f - v ∧ (e=f ∨ e - t=1 / 4))) ∧
      (e - t=1 / 4 → ∀ i, law e t i=1 / 4) ∧ ∀ v ∈ Set.Icc 0 e, t<v → law e t 0 < law e v 0 := by
  intro prob law
  have reset (P : Fin 4 → ℝ) (one : P 0 + P 1 + P 2 + P 3=1) : step e t (step e t P)=law e t := by
    have last : P 3=1 - P 0 - P 1 - P 2 := by linarith only [one]
    funext i; fin_cases i <;> norm_num [step, law, last] <;> ring
  have one : law e t 0 + law e t 1 + law e t 2 + law e t 3=1 := by dsimp [law]; ring
  have u := sub_nonneg.mpr joint.2
  have h : 0 ≤ 1 - 2 * e + t := by linarith [error.2, joint.1]
  have keep : 0 ≤ 1 - 2 * (e - t) := by linarith [error.2, joint.1]
  have mass : prob (law e t) := by
    refine ⟨?_, one⟩; intro i; fin_cases i <;> norm_num [law] <;>
      nlinarith only [mul_nonneg keep h, mul_nonneg keep joint.1, mul_nonneg u joint.1,
        mul_nonneg u h, u]
  have fixed : step e t (law e t)=law e t := by
    funext i; fin_cases i <;> norm_num [step, law] <;> ring
  refine ⟨mass, fun P hP => reset P hP.2, ?_, ?_, ?_, ?_⟩
  · intro P hP; constructor
    · intro stays; have two := reset P hP.2; rwa [stays, stays] at two
    · rintro rfl; exact fixed
  · intro f v _ _; constructor
    · intro same; have cc := congrFun same 0; have du := congrFun same 1
      change e - t=f - v at du; refine ⟨du, ?_⟩
      dsimp [law] at cc; rw [← du] at cc
      have zero : (e - f) * (4 * (e - t) - 1)=0 := by linarith only [cc]
      rcases mul_eq_zero.mp zero with z|z
      · exact Or.inl (sub_eq_zero.mp z)
      · exact Or.inr (by linarith only [z])
    · rintro ⟨du, eq|q⟩
      · subst f; have same : t=v := by linarith only [du]
        rw [same]
      · have q' : f - v=1 / 4 := du ▸ q
        funext i; fin_cases i <;> norm_num [law, q, q'] <;> ring
  · intro q i; fin_cases i <;> norm_num [law, q] <;> ring
  · intro v _ more; dsimp [law]; nlinarith only [mul_pos (sub_pos.mpr more)
      (show 0<3 - 4 * e by linarith [error.2])]

end MathlibExt.GameTheory.ReciprocityErrorSplit
