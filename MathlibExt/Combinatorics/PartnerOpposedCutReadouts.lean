/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Calibration from partner-opposed cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut size and randomized vertex labels, pp. 31–32. Vadhan counts edges crossing a random
vertex labeling. The paired-cut restriction, identification of cross-edge contrasts and exact
probe family are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PartnerOpposedCutReadouts
open Finset
variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **Cut score under opposed partner labels.** Place the two vertices of each
pair on opposite sides. The constant $c$ is the total internal edge weight. Between two
ordered pairs, the weight cut is the sum on opposite named ends if their orientations agree,
and the sum on corresponding named ends otherwise. Count each unordered pair of pairs once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut size and randomized vertex labels, pp. 31–32. Vadhan scores a cut by the edges
crossing its two labels. This paired orientation experiment is defined here. -/
noncomputable def score (c : ℝ) (op same : I → I → ℝ) (S : Finset I) :=
  c+∑ i,∑ j,if i < j then (if (i∈S ↔ j∈S) then op i j else same i j) else 0

/-- **Double flips recover every observable paired-cut contrast.** For a weighted
graph with paired vertices, compare the scores when a subset of pairs reverses orientation.
The scores at the baseline, each singleton and each double flip determine every possible
score. Two graphs are indistinguishable exactly when they have equal baseline totals and
equal off-pair differences between corresponding-end and opposite-end weights. No individual
internal pair edge or finer decomposition of the four connecting weights is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut size and randomized vertex labels, pp. 31–32. Vadhan studies cuts of labeled
vertices. The opposed orientations and reconstruction from single and double flips are proved
here. -/
theorem readouts (c : ℝ) (o s : I → I → ℝ) :
    let F := score c o s; let g := fun i j ↦ s i j-o i j
    (∀ i j,i < j → F {i}+F {j}-F {i,j}-F ∅=2*g i j) ∧
      ∀ d : ℝ,∀ p q : I → I → ℝ,let G := score d p q
        ((∀ S,F S=G S) ↔ F ∅=G ∅ ∧ ∀ i j,i < j → g i j=q i j-p i j) ∧
          ((∀ S,F S=G S) ↔ ∀ S : Finset I,S.card ≤ 2 → F S=G S) := by
  classical
  intro F g
  let bit := fun (S : Finset I) (i j : I) ↦ if (i∈S ↔ j∈S) then (0:ℝ) else 1
  have exp (d : ℝ) (p q : I → I → ℝ) S : score d p q S=score d p q ∅+
      ∑ i,∑ j,if i < j then bit S i j*(q i j-p i j) else 0 := by
    dsimp [score]; rw [add_assoc,← sum_add_distrib]
    congr 1; apply sum_congr rfl; intro i _; rw [← sum_add_distrib]; apply sum_congr rfl
    intro j _; dsimp [bit]; split_ifs <;> ring
  have extract (d : ℝ) (p q : I → I → ℝ) (a b : I) (ab : a < b) :
      score d p q {a}+score d p q {b}-score d p q {a,b}-score d p q ∅=2*(q a b-p a b) := by
    let v := fun S (i j : I) ↦ if i < j then bit S i j*(q i j-p i j) else 0
    have e S : score d p q S=score d p q ∅+∑ i,∑ j,v S i j := exp _ _ _ _
    have cell i j : v {a} i j+v {b} i j-v {a,b} i j=
        if i=a ∧ j=b then 2*(q a b-p a b) else 0 := by
      by_cases lt : i < j
      · have scalar (i j : I) (lt : i < j) (w : ℝ) :
            bit {a} i j*w+bit {b} i j*w-bit {a,b} i j*w=(if i=a ∧ j=b then 2*w else 0) := by
          have tri (x : I) : x=a ∨ x=b ∨ (x≠a ∧ x≠b) := by tauto
          rcases tri i with z|z|⟨ia,ib⟩ <;> try subst i
          all_goals rcases tri j with z|z|⟨ja,jb⟩ <;> try subst j
          all_goals first | exact ((lt_irrefl _ lt).elim) | exact ((ab.not_gt lt).elim) |
            first | simp [bit,ja,jb,ia,ib] |
              simp [bit,ab.ne,ab.ne.symm,ja,jb] |
              simp [bit,ab.ne,ab.ne.symm,ia,ib] | simp [bit,ab.ne,ab.ne.symm]; ring
        dsimp only [v]; rw [ite_eq_left lt,ite_eq_left lt,ite_eq_left lt,scalar i j lt]
        by_cases yes : i=a ∧ j=b
        · obtain ⟨rfl,rfl⟩ := yes; rfl
        · simp [yes]
      · have no : ¬(i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩; exact lt ab
        simp [v,lt,no]
    have h := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ ↦
      sum_congr (s₁ := univ) rfl (fun j _ ↦ cell i j))
    simp only [sum_sub_distrib,sum_add_distrib,ite_and,sum_ite_irrel,
      sum_ite_eq',mem_univ,ite_true,sum_const_zero] at h
    rw [e {a},e {b},e {a,b}]; linarith only [h]
  refine ⟨extract _ _ _,?_⟩; intro d p q G
  have all : (∀ S,F S=G S) ↔ F ∅=G ∅ ∧ ∀ i j,i < j → g i j=q i j-p i j := by
    constructor
    · intro h; refine ⟨h ∅,?_⟩; intro i j lt; have a := extract c o s i j lt
      have b := extract d p q i j lt
      change F {i}+F {j}-F {i,j}-F ∅=_ at a; change G {i}+G {j}-G {i,j}-G ∅=_ at b
      simp_rw [h] at a; dsimp [g]; linarith only [a,b]
    · rintro ⟨base,same⟩ S; rw [show F S=_ from exp c o s S,show G S=_ from exp d p q S]
      change F ∅+_=G ∅+_
      rw [base]; congr 1; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      by_cases lt : i < j; · simp only [ite_eq_left lt]
                             rw [show s i j-o i j=q i j-p i j from same i j lt]
      simp [lt]
  refine ⟨all,⟨fun h S _ ↦ h S,?_⟩⟩; intro small; apply all.mpr
  refine ⟨small ∅ (by simp),?_⟩; intro i j lt
  have a := extract c o s i j lt; have b := extract d p q i j lt
  change F {i}+F {j}-F {i,j}-F ∅=_ at a; change G {i}+G {j}-G {i,j}-G ∅=_ at b
  rw [small {i} (by simp),small {j} (by simp),small {i,j} ((card_insert_le ..).trans (by simp)),
    small ∅ (by simp)] at a
  dsimp [g]; linarith only [a,b]

end MathlibExt.Combinatorics.PartnerOpposedCutReadouts
