/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Under richness, independence characterizes the Luce rule

A random choice rule on the finite menus of a set $S$ of options gives, for every nonempty finite
menu $A$ and every finite set $B$, the probability $\rho(B, A)$ of choosing an option of $B$ from
$A$. It is a Luce rule when every option $s$ has a value $v(s) > 0$ and
$\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$ for every menu $A$ containing $s$. Independence asks
that whether options of $A$ are chosen from $A \cup C$ at least as often as options of $B$ from
$B \cup C$ does not depend on the set $C$, disjoint from $A \cup B$. Richness asks that every
probability in $(0, 1)$ of choosing from a menu $A$ be reached by adding to $A$ a finite set of
options that avoids any given finite set. Under richness, a random choice rule satisfies
independence exactly when it is a Luce rule, and its values are unique up to a positive factor.

## Main definitions

* `IsRandomChoiceRule`: a random choice rule on the finite menus of `S`.
* `SatisfiesIndependence`, `IsRich`: independence and richness.
* `LuceRepresents`, `IsLuceRule`: values representing a rule, and Luce rules.

## Main results

* `satisfiesIndependence_iff_isLuceRule`: a rich random choice rule satisfies independence if and
  only if it is a Luce rule, and the values representing a random choice rule are unique up to a
  positive factor.

## Implementation notes

* A random choice rule is a real function `ρ B A` of two finite sets; only its values at nonempty
  menus `A` are constrained.
* Menus here are finite, so richness can hold only if $S$ is uncountable: for fixed $A$ and $C$
  it asks for uncountably many values $\rho(A, A \cup B)$, while a countable $S$ has only
  countably many finite subsets $B$.
* Write $q(A, X) = \rho(A, A \cup X)$ for disjoint $A$ and $X$, and call $A$ and $A'$
  indifferent when $q(A, X) = q(A', X)$ for every nonempty $X$ disjoint from both; by
  independence, one such $X$ suffices. The first steps follow Lemmas A.1–A.4 of the source's
  Appendix A.2, up to the fact that disjoint $A$ and $B$ with $q(A, B) = 1/2$ are indifferent.
  The rest takes a different route: indifferent sets can replace each other inside a union, and
  the members of a family of pairwise disjoint indifferent sets are chosen equally often from
  their union. The odds $V(A)$ of $A$ against a fixed reference set then satisfy
  $q(A, B) = V(A) / (V(A) + V(B))$: first for rational values, through such families, then in
  general by monotonicity and the density of the rationals. The additivity of $\rho$ makes $V$
  additive, and the values of the options are $v(s) = V(\{s\})$.

## References

* [F. Gul, P. Natenzon and W. Pesendorfer, *Random choice as behavioral optimization*
  (§2 and Appendix A.2)][gul2014random]
-/

@[expose] public section

namespace Domains.Economics.StochasticChoice

variable {S : Type*} [DecidableEq S]

/-- **Random choice rules.** Let $S$ be a set of options with decidable equality, and let $\rho$
assign a real number $\rho(B, A)$ to every pair of finite sets $B, A \subseteq S$. Then $\rho$ is a
random choice rule if for every nonempty finite set $A \subseteq S$:
$0 \le \rho(B, A) \le 1$ for every finite set $B \subseteq S$;
$\rho(B \cup C, A) = \rho(B, A) + \rho(C, A)$ for all disjoint finite sets $B, C \subseteq S$; and
$\rho(A, A) = 1$. The number $\rho(B, A)$ is read as the probability of choosing an option of $B$
from the menu $A$. Nothing is required of the values $\rho(B, \emptyset)$.

Source: [F. Gul, P. Natenzon and W. Pesendorfer, *Random choice as behavioral optimization*
(§2, the definition of a random choice rule and (rcr))][gul2014random], stated there for any
proper collection of sets, with $\rho$ defined only at nonempty menus $A$; here for the finite
subsets of $S$. -/
structure IsRandomChoiceRule (ρ : Finset S → Finset S → ℝ) : Prop where
  nonneg : ∀ B A : Finset S, A.Nonempty → 0 ≤ ρ B A
  le_one : ∀ B A : Finset S, A.Nonempty → ρ B A ≤ 1
  add : ∀ B C A : Finset S, A.Nonempty → Disjoint B C → ρ (B ∪ C) A = ρ B A + ρ C A
  self : ∀ A : Finset S, A.Nonempty → ρ A A = 1

/-- **Independence of a random choice rule.** Let $S$ be a set of options with decidable
equality, and let $\rho$ assign a real number $\rho(B, A)$ to every pair of finite sets
$B, A \subseteq S$. Then $\rho$ satisfies independence if for all finite sets $A, B \subseteq S$,
possibly empty, and all nonempty finite sets $C, D \subseteq S$ with
$(A \cup B) \cap (C \cup D) = \emptyset$, the inequality $\rho(A, A \cup C) \ge \rho(B, B \cup C)$
implies $\rho(A, A \cup D) \ge \rho(B, B \cup D)$.

Source: [F. Gul, P. Natenzon and W. Pesendorfer, *Random choice as behavioral optimization*
(§2, Independence)][gul2014random], stated there for random choice rules on any proper
collection of sets; here for the finite subsets of $S$ and every such $\rho$. -/
def SatisfiesIndependence (ρ : Finset S → Finset S → ℝ) : Prop :=
  ∀ A B C D : Finset S, C.Nonempty → D.Nonempty → Disjoint (A ∪ B) (C ∪ D) →
    ρ B (B ∪ C) ≤ ρ A (A ∪ C) → ρ B (B ∪ D) ≤ ρ A (A ∪ D)

/-- **Rich random choice rules.** Let $S$ be a set of options with decidable equality, and let
$\rho$ assign a real number $\rho(B, A)$ to every pair of finite sets $B, A \subseteq S$. Then
$\rho$ is rich if for every nonempty finite set $A \subseteq S$, every finite set $C \subseteq S$
and every real number $\delta$ with $0 < \delta < 1$, there is a finite set $B \subseteq S$ with
$B \cap C = \emptyset$ and $\rho(A, A \cup B) = \delta$; the set $B$ may meet $A$.

Source: [F. Gul, P. Natenzon and W. Pesendorfer, *Random choice as behavioral optimization*
(§2, Richness)][gul2014random], stated there for random choice rules on any proper
collection of sets; here for the finite subsets of $S$ and every such $\rho$. -/
def IsRich (ρ : Finset S → Finset S → ℝ) : Prop :=
  ∀ A C : Finset S, A.Nonempty → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ B : Finset S, Disjoint B C ∧ ρ A (A ∪ B) = δ

omit [DecidableEq S] in
/-- **Values representing a random choice rule.** Let $S$ be a set of options, let $\rho$ assign
a real number $\rho(B, A)$ to every pair of finite sets $B, A \subseteq S$, and let
$v : S \to \mathbb{R}$. Then $v$ represents $\rho$ if $\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$
for every finite set $A \subseteq S$ and every $s \in A$, where a quotient by $0$ is $0$.

Source: [F. Gul, P. Natenzon and W. Pesendorfer, *Random choice as behavioral optimization*
(§2, the equation of a Luce rule and the definition of a Luce value representing a
rule)][gul2014random], stated there for random choice rules and positive values $v$; for other
$\rho$ and $v$ the definition is derived here. -/
def LuceRepresents (v : S → ℝ) (ρ : Finset S → Finset S → ℝ) : Prop :=
  ∀ (A : Finset S) (s : S), s ∈ A → ρ {s} A = v s / ∑ t ∈ A, v t

omit [DecidableEq S] in
/-- **Luce rules.** Let $S$ be a set of options, and let $\rho$ assign a real number
$\rho(B, A)$ to every pair of finite sets $B, A \subseteq S$. Then $\rho$ is a Luce rule if there
is a function $v : S \to \mathbb{R}$ with $v(s) > 0$ for every $s \in S$ such that
$\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$ for every finite set $A \subseteq S$ and every
$s \in A$. If $S$ is empty, every such $\rho$ is a Luce rule.

Source: [F. Gul, P. Natenzon and W. Pesendorfer, *Random choice as behavioral optimization*
(§2, Luce values and Luce rules)][gul2014random], stated there for random choice rules on
any proper collection of sets, with a positive, countably additive Luce value, which on finite
sets is the sum of its values $v(s)$ on single options; here for the finite subsets of $S$ and
every such $\rho$. -/
def IsLuceRule (ρ : Finset S → Finset S → ℝ) : Prop :=
  ∃ v : S → ℝ, (∀ s, 0 < v s) ∧ LuceRepresents v ρ

section Proof

variable {ρ : Finset S → Finset S → ℝ}

/-- Closes a disjointness goal between unions of finite sets from disjointness facts between
their parts. -/
local macro "disj" : tactic =>
  `(tactic| (simp only [Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_empty_left, Finset.disjoint_empty_right, Finset.empty_union,
      Finset.union_empty, true_and, and_true] at * <;>
    (try simp only [disjoint_comm] at *) <;> tauto))

/-- Closes an equality between unions of the same finite sets. -/
local macro "uni" : tactic =>
  `(tactic| (ext; simp only [Finset.mem_union]; tauto))

private theorem rcr_empty (hρ : IsRandomChoiceRule ρ) {A : Finset S} (hA : A.Nonempty) :
    ρ ∅ A = 0 := by
  have h := hρ.add ∅ ∅ A hA (Finset.disjoint_empty_left _)
  rw [Finset.empty_union] at h
  linarith

private theorem rcr_eq_zero (hρ : IsRandomChoiceRule ρ) {A B : Finset S} (hA : A.Nonempty)
    (hBA : Disjoint B A) : ρ B A = 0 := by
  have h := hρ.add A B A hA hBA.symm
  have h1 := hρ.le_one (A ∪ B) A hA
  rw [h, hρ.self A hA] at h1
  linarith [hρ.nonneg B A hA]

private theorem rcr_inter (hρ : IsRandomChoiceRule ρ) {A : Finset S} (hA : A.Nonempty)
    (B : Finset S) : ρ B A = ρ (B ∩ A) A := by
  conv_lhs => rw [← Finset.sdiff_union_inter B A]
  rw [hρ.add _ _ A hA (Finset.disjoint_sdiff_inter B A),
    rcr_eq_zero hρ hA Finset.sdiff_disjoint, zero_add]

private theorem rcr_biUnion (hρ : IsRandomChoiceRule ρ) {A : Finset S} (hA : A.Nonempty)
    {ι : Type*} (I : Finset ι) (T : ι → Finset S)
    (hT : (I : Set ι).PairwiseDisjoint T) : ρ (I.biUnion T) A = ∑ i ∈ I, ρ (T i) A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [rcr_empty hρ hA]
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, hρ.add _ _ A hA, Finset.sum_insert hi,
      ih (hT.subset (by simp))]
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact hT (by simp) (by simp [hj]) (by rintro rfl; exact hi hj)

private theorem rcr_sum_singleton (hρ : IsRandomChoiceRule ρ) {A : Finset S} (hA : A.Nonempty)
    (B : Finset S) : ρ B A = ∑ s ∈ B, ρ {s} A := by
  conv_lhs => rw [← Finset.biUnion_singleton_eq_self (s := B)]
  exact rcr_biUnion hρ hA B _ (fun s _ t _ hst => Finset.disjoint_singleton.2 hst)

private theorem add_swap (hρ : IsRandomChoiceRule ρ) {A X : Finset S} (hA : A.Nonempty)
    (hAX : Disjoint A X) : ρ A (A ∪ X) + ρ X (X ∪ A) = 1 := by
  have hne : (A ∪ X).Nonempty := Finset.union_nonempty.2 (Or.inl hA)
  rw [Finset.union_comm X A, ← hρ.add A X _ hne hAX, hρ.self _ hne]

private theorem union_split (hρ : IsRandomChoiceRule ρ) {A X Y : Finset S} (hX : X.Nonempty)
    (hAX : Disjoint A X) (hXY : Disjoint X Y) :
    ρ (A ∪ X) (A ∪ X ∪ Y) = ρ A (A ∪ (X ∪ Y)) + 1 - ρ (A ∪ Y) (A ∪ Y ∪ X) := by
  have hne : (A ∪ X ∪ Y).Nonempty :=
    Finset.union_nonempty.2 (Or.inl (Finset.union_nonempty.2 (Or.inr hX)))
  have h3 := add_swap hρ hX (Finset.disjoint_union_right.2 ⟨hAX.symm, hXY⟩)
  have h1 : A ∪ X ∪ Y = A ∪ (X ∪ Y) := Finset.union_assoc _ _ _
  have h2 : A ∪ X ∪ Y = X ∪ (A ∪ Y) := by uni
  rw [hρ.add A X _ hne hAX, show ρ A (A ∪ X ∪ Y) = ρ A (A ∪ (X ∪ Y)) by rw [h1],
    show ρ X (A ∪ X ∪ Y) = ρ X (X ∪ (A ∪ Y)) by rw [h2]]
  linarith

/-! ### Luce rules satisfy independence, and their values are unique up to scale -/

private theorem luce_prob (hρ : IsRandomChoiceRule ρ) {v : S → ℝ} (hv : LuceRepresents v ρ)
    {A : Finset S} (hA : A.Nonempty) (B : Finset S) :
    ρ B A = (∑ s ∈ B ∩ A, v s) / ∑ s ∈ A, v s := by
  rw [rcr_inter hρ hA, rcr_sum_singleton hρ hA, Finset.sum_div]
  exact Finset.sum_congr rfl fun s hs => hv A s (Finset.mem_inter.1 hs).2

private theorem luce_q (hρ : IsRandomChoiceRule ρ) {v : S → ℝ} (hv : LuceRepresents v ρ)
    {X C : Finset S} (hC : C.Nonempty) (hXC : Disjoint X C) :
    ρ X (X ∪ C) = (∑ s ∈ X, v s) / ((∑ s ∈ X, v s) + ∑ s ∈ C, v s) := by
  rw [luce_prob hρ hv (Finset.union_nonempty.2 (Or.inr hC)),
    Finset.inter_eq_left.2 Finset.subset_union_left, Finset.sum_union hXC]

private theorem satisfiesIndependence_of_isLuceRule (hρ : IsRandomChoiceRule ρ)
    (h : IsLuceRule ρ) : SatisfiesIndependence ρ := by
  obtain ⟨v, hv, hrep⟩ := h
  intro A B C D hC hD hdisj hle
  rw [luce_q hρ hrep hC (by disj), luce_q hρ hrep hC (by disj)] at hle
  rw [luce_q hρ hrep hD (by disj), luce_q hρ hrep hD (by disj)]
  have hvA : 0 ≤ ∑ s ∈ A, v s := Finset.sum_nonneg fun s _ => (hv s).le
  have hvB : 0 ≤ ∑ s ∈ B, v s := Finset.sum_nonneg fun s _ => (hv s).le
  have hvC : 0 < ∑ s ∈ C, v s := Finset.sum_pos (fun s _ => hv s) hC
  have hvD : 0 < ∑ s ∈ D, v s := Finset.sum_pos (fun s _ => hv s) hD
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle ⊢
  have hBA : ∑ s ∈ B, v s ≤ ∑ s ∈ A, v s := by nlinarith
  nlinarith

omit [DecidableEq S] in
private theorem luceRepresents_iff {v w : S → ℝ} (hv : ∀ s, 0 < v s) (hw : ∀ s, 0 < w s)
    (hrep : LuceRepresents v ρ) :
    LuceRepresents w ρ ↔ ∃ α : ℝ, 0 < α ∧ ∀ s, w s = α * v s := by
  classical
  constructor
  · intro hrepw
    rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
    · exact ⟨1, one_pos, fun s => isEmptyElim s⟩
    refine ⟨w s₀ / v s₀, div_pos (hw s₀) (hv s₀), fun s => ?_⟩
    by_cases hs : s = s₀
    · subst hs
      field_simp [(hv s).ne']
    have hmem : s ∈ ({s, s₀} : Finset S) := Finset.mem_insert_self _ _
    have h := (hrep {s, s₀} s hmem).symm.trans (hrepw {s, s₀} s hmem)
    rw [Finset.sum_pair hs, Finset.sum_pair hs] at h
    have h1 := hv s
    have h2 := hv s₀
    have h3 := hw s
    have h4 := hw s₀
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    field_simp
    linarith
  · rintro ⟨α, hα, hwv⟩ A s hs
    rw [hrep A s hs, hwv s, Finset.sum_congr rfl fun t _ => hwv t, ← Finset.mul_sum,
      mul_div_mul_left _ _ hα.ne']

/-! ### Rich rules with independence -/

/-- The hypotheses of the hard direction, bundled. -/
private structure Hyps (ρ : Finset S → Finset S → ℝ) : Prop where
  rcr : IsRandomChoiceRule ρ
  indep : SatisfiesIndependence ρ
  rich : IsRich ρ

private theorem exists_disjoint_eq (h : Hyps ρ) {A : Finset S} (hA : A.Nonempty) (F : Finset S)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ B : Finset S, B.Nonempty ∧ Disjoint B F ∧ Disjoint B A ∧ ρ A (A ∪ B) = δ := by
  obtain ⟨B, hBF, hB⟩ := h.rich A (F ∪ A) hA δ h0 h1
  refine ⟨B, ?_, (Finset.disjoint_union_right.1 hBF).1, (Finset.disjoint_union_right.1 hBF).2,
    hB⟩
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [Finset.union_empty, h.rcr.self A hA] at hB
  linarith

private theorem exists_fresh (h : Hyps ρ) {A : Finset S} (hA : A.Nonempty) (F : Finset S) :
    ∃ B : Finset S, B.Nonempty ∧ Disjoint B F := by
  obtain ⟨B, hB, hBF, -, -⟩ :=
    exists_disjoint_eq h hA F (δ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨B, hB, hBF⟩

private theorem q_pos (h : Hyps ρ) {A X : Finset S} (hA : A.Nonempty) (hX : X.Nonempty)
    (hAX : Disjoint A X) : 0 < ρ A (A ∪ X) := by
  refine lt_of_not_ge fun hle => ?_
  obtain ⟨D, hD, -, hDA, hAD⟩ :=
    exists_disjoint_eq h hA ∅ (δ := 1 / 2) (by norm_num) (by norm_num)
  have := h.indep ∅ A X D hX hD (by disj)
    (by rw [Finset.empty_union, rcr_empty h.rcr hX]; exact hle)
  rw [Finset.empty_union, rcr_empty h.rcr hD, hAD] at this
  norm_num at this

private theorem q_lt_one (h : Hyps ρ) {A X : Finset S} (hA : A.Nonempty) (hX : X.Nonempty)
    (hAX : Disjoint A X) : ρ A (A ∪ X) < 1 := by
  linarith [add_swap h.rcr hA hAX, q_pos h hX hA hAX.symm]

/-- Stochastic indifference: `A` and `B` are chosen equally often against every nonempty set
disjoint from both. -/
private def Indiff (ρ : Finset S → Finset S → ℝ) (A B : Finset S) : Prop :=
  ∀ C : Finset S, C.Nonempty → Disjoint (A ∪ B) C → ρ A (A ∪ C) = ρ B (B ∪ C)

private theorem indiff_of_eq (h : Hyps ρ) {A B C : Finset S} (hC : C.Nonempty)
    (hdisj : Disjoint (A ∪ B) C) (heq : ρ A (A ∪ C) = ρ B (B ∪ C)) : Indiff ρ A B := by
  intro D hD hdD
  have hCD : Disjoint (A ∪ B) (C ∪ D) := Finset.disjoint_union_right.2 ⟨hdisj, hdD⟩
  have hCD' : Disjoint (B ∪ A) (C ∪ D) := by rwa [Finset.union_comm B A]
  exact le_antisymm (h.indep B A C D hC hD hCD' heq.le) (h.indep A B C D hC hD hCD heq.ge)

private theorem lt_transfer (h : Hyps ρ) {A B C D : Finset S} (hC : C.Nonempty)
    (hD : D.Nonempty) (hdisj : Disjoint (A ∪ B) (C ∪ D)) (hlt : ρ B (B ∪ C) < ρ A (A ∪ C)) :
    ρ B (B ∪ D) < ρ A (A ∪ D) := by
  refine lt_of_not_ge fun hle => ?_
  have hdisj' : Disjoint (B ∪ A) (D ∪ C) := by
    rw [Finset.union_comm B A, Finset.union_comm D C]
    exact hdisj
  exact absurd (h.indep B A D C hD hC hdisj' hle) (not_le.2 hlt)

private theorem Indiff.symm {A B : Finset S} (hAB : Indiff ρ A B) : Indiff ρ B A :=
  fun C hC hdisj => (hAB C hC (by rwa [Finset.union_comm])).symm

private theorem indiff_trans (h : Hyps ρ) {A B E : Finset S} (hA : A.Nonempty)
    (hAB : Indiff ρ A B) (hBE : Indiff ρ B E) : Indiff ρ A E := by
  obtain ⟨C, hC, hCF⟩ := exists_fresh h hA (A ∪ B ∪ E)
  exact indiff_of_eq h hC (by disj) ((hAB C hC (by disj)).trans (hBE C hC (by disj)))

private theorem Indiff.context (hρ : IsRandomChoiceRule ρ) {X X' Z : Finset S}
    (hXX' : Indiff ρ X X') (hZ : Z.Nonempty) (hdisj : Disjoint Z (X ∪ X')) :
    ρ Z (Z ∪ X) = ρ Z (Z ∪ X') := by
  have h1 := add_swap hρ hZ (Finset.disjoint_union_right.1 hdisj).1
  have h2 := add_swap hρ hZ (Finset.disjoint_union_right.1 hdisj).2
  have h3 := hXX' Z hZ hdisj.symm
  linarith

private theorem indiff_of_context (h : Hyps ρ) {X X' Z : Finset S} (hZ : Z.Nonempty)
    (hdisj : Disjoint Z (X ∪ X')) (heq : ρ Z (Z ∪ X) = ρ Z (Z ∪ X')) : Indiff ρ X X' := by
  have h1 := add_swap h.rcr hZ (Finset.disjoint_union_right.1 hdisj).1
  have h2 := add_swap h.rcr hZ (Finset.disjoint_union_right.1 hdisj).2
  exact indiff_of_eq h hZ hdisj.symm (by linarith)

private theorem half_le (h : Hyps ρ) {B D E : Finset S} (hB : B.Nonempty) (hD : D.Nonempty)
    (hE : E.Nonempty) (hBD : Disjoint B D) (hBE : Disjoint B E) (hDE : Disjoint D E)
    (h1 : ρ B (B ∪ D) = 1 / 2) (h2 : ρ D (D ∪ E) = 1 / 2) : ρ B (B ∪ E) ≤ 1 / 2 := by
  refine le_of_not_gt fun hgt => ?_
  have hED : ρ E (E ∪ D) = 1 / 2 := by linarith [add_swap h.rcr hD hDE]
  have hDB : ρ D (D ∪ B) = 1 / 2 := by linarith [add_swap h.rcr hB hBD]
  have hEB : ρ E (E ∪ B) < 1 / 2 := by linarith [add_swap h.rcr hB hBE]
  have hBEi : Indiff ρ B E := indiff_of_eq h hD (by disj) (h1.trans hED.symm)
  obtain ⟨W, hW, hWF⟩ := exists_fresh h hB (B ∪ D ∪ E)
  have k1 : ρ D (D ∪ W) < ρ B (B ∪ W) :=
    lt_transfer h hE hW (by disj) (by rw [h2]; exact hgt)
  have k2 : ρ E (E ∪ W) < ρ D (D ∪ W) :=
    lt_transfer h hB hW (by disj) (by rw [hDB]; exact hEB)
  have k3 := hBEi W hW (by disj)
  linarith

private theorem half_trans (h : Hyps ρ) {B D E : Finset S} (hB : B.Nonempty) (hD : D.Nonempty)
    (hE : E.Nonempty) (hBD : Disjoint B D) (hBE : Disjoint B E) (hDE : Disjoint D E)
    (h1 : ρ B (B ∪ D) = 1 / 2) (h2 : ρ D (D ∪ E) = 1 / 2) : ρ B (B ∪ E) = 1 / 2 := by
  have hED : ρ E (E ∪ D) = 1 / 2 := by linarith [add_swap h.rcr hD hDE]
  have hDB : ρ D (D ∪ B) = 1 / 2 := by linarith [add_swap h.rcr hB hBD]
  have k := half_le h hE hD hB hDE.symm hBE.symm hBD.symm hED hDB
  linarith [half_le h hB hD hE hBD hBE hDE h1 h2, add_swap h.rcr hB hBE]

private theorem indiff_of_half (h : Hyps ρ) {A B : Finset S} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (h12 : ρ A (A ∪ B) = 1 / 2) : Indiff ρ A B := by
  obtain ⟨D, hD, hDA, hDB, hBD⟩ :=
    exists_disjoint_eq h hB A (δ := 1 / 2) (by norm_num) (by norm_num)
  have hAD := half_trans h hA hB hD hAB hDA.symm hDB.symm h12 hBD
  exact indiff_of_eq h hD (by disj) (hAD.trans hBD.symm)

private theorem exists_indiff (h : Hyps ρ) {A : Finset S} (hA : A.Nonempty) (F : Finset S) :
    ∃ B : Finset S, B.Nonempty ∧ Disjoint B F ∧ Disjoint B A ∧ Indiff ρ B A := by
  obtain ⟨B, hB, hBF, hBA, h12⟩ :=
    exists_disjoint_eq h hA F (δ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨B, hB, hBF, hBA, (indiff_of_half h hA hB hBA.symm h12).symm⟩

/-- The key identity behind replacement: swapping the roles of `X` and `Y` changes the sign of
the difference between `A ∪ X` and `A' ∪ X` chosen against `Y`. -/
private theorem rep_key (h : Hyps ρ) {A A' X Y : Finset S} (hAA' : Indiff ρ A A')
    (hX : X.Nonempty) (hXA : Disjoint X (A ∪ A')) (hYA : Disjoint Y (A ∪ A'))
    (hXY : Disjoint X Y) :
    ρ (A ∪ X) (A ∪ X ∪ Y) - ρ (A' ∪ X) (A' ∪ X ∪ Y) =
      -(ρ (A ∪ Y) (A ∪ Y ∪ X) - ρ (A' ∪ Y) (A' ∪ Y ∪ X)) := by
  rw [union_split h.rcr (A := A) hX (by disj) hXY, union_split h.rcr (A := A') hX (by disj) hXY,
    hAA' (X ∪ Y) (Finset.union_nonempty.2 (Or.inl hX)) (by disj)]
  ring

private theorem rep_not_lt (h : Hyps ρ) {A A' R C : Finset S} (hA : A.Nonempty)
    (hAA' : Indiff ρ A A') (hR : R.Nonempty) (hC : C.Nonempty) (hRA : Disjoint R (A ∪ A'))
    (hCA : Disjoint C (A ∪ A')) (hRC : Disjoint R C) :
    ¬ ρ (A' ∪ R) (A' ∪ R ∪ C) < ρ (A ∪ R) (A ∪ R ∪ C) := by
  intro hlt
  obtain ⟨D, hD, hDF⟩ := exists_fresh h hA (A ∪ A' ∪ R ∪ C)
  have hDA : Disjoint D (A ∪ A') := by disj
  have hDR : Disjoint D R := by disj
  have hDC : Disjoint D C := by disj
  have e1 := rep_key h hAA' hR hRA hCA hRC
  have s1 : ρ (A ∪ C) (A ∪ C ∪ R) < ρ (A' ∪ C) (A' ∪ C ∪ R) := by linarith
  have s2 : ρ (A ∪ C) (A ∪ C ∪ D) < ρ (A' ∪ C) (A' ∪ C ∪ D) :=
    lt_transfer h hR hD (by disj) s1
  have e2 := rep_key h hAA' hC hCA hDA hDC.symm
  have s3 : ρ (A' ∪ D) (A' ∪ D ∪ C) < ρ (A ∪ D) (A ∪ D ∪ C) := by linarith
  have s4 : ρ (A' ∪ D) (A' ∪ D ∪ R) < ρ (A ∪ D) (A ∪ D ∪ R) :=
    lt_transfer h hC hR (by disj) s3
  have e3 := rep_key h hAA' hD hDA hRA hDR
  have s5 : ρ (A ∪ R) (A ∪ R ∪ D) < ρ (A' ∪ R) (A' ∪ R ∪ D) := by linarith
  have s6 : ρ (A' ∪ R) (A' ∪ R ∪ D) < ρ (A ∪ R) (A ∪ R ∪ D) :=
    lt_transfer h hC hD (by disj) hlt
  linarith

/-- Stochastically indifferent sets can replace each other inside a union. -/
private theorem indiff_union (h : Hyps ρ) {A A' R : Finset S} (hA : A.Nonempty)
    (hA' : A'.Nonempty) (hAA' : Indiff ρ A A') (hR : R.Nonempty) (hRA : Disjoint R (A ∪ A')) :
    Indiff ρ (A ∪ R) (A' ∪ R) := by
  obtain ⟨C, hC, hCF⟩ := exists_fresh h hA (A ∪ A' ∪ R)
  have hCA : Disjoint C (A ∪ A') := by disj
  have hRC : Disjoint R C := by disj
  have hRA' : Disjoint R (A' ∪ A) := by rwa [Finset.union_comm]
  have hCA' : Disjoint C (A' ∪ A) := by rwa [Finset.union_comm]
  have k1 := rep_not_lt h hA hAA' hR hC hRA hCA hRC
  have k2 := rep_not_lt h hA' hAA'.symm hR hC hRA' hCA' hRC
  exact indiff_of_eq h hC (by disj) (le_antisymm (not_lt.1 k1) (not_lt.1 k2))

/-- Disjoint stochastically indifferent sets are chosen equally often from every menu that
contains both. -/
private theorem menu_eq (h : Hyps ρ) {A B X : Finset S} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (hE : Indiff ρ A B) (hXA : Disjoint X A) (hXB : Disjoint X B) :
    ρ A (A ∪ B ∪ X) = ρ B (A ∪ B ∪ X) := by
  obtain ⟨Y, hY, hYF, hYA, hYi⟩ := exists_indiff h hA (A ∪ B ∪ X)
  have hBXA : Indiff ρ (B ∪ X) (A ∪ X) := by
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simpa using hE.symm
    · exact indiff_union h hB hA hE.symm hX (by disj)
  have hYB : Indiff ρ Y B := indiff_trans h hY hYi hE
  have k1 := Indiff.context h.rcr hYi.symm (Z := B ∪ X)
    (Finset.union_nonempty.2 (Or.inl hB)) (by disj)
  have k2 := hBXA Y hY (by disj)
  have k3 := Indiff.context h.rcr hYB (Z := A ∪ X)
    (Finset.union_nonempty.2 (Or.inl hA)) (by disj)
  have s1 := add_swap h.rcr hA (show Disjoint A (B ∪ X) by disj)
  have s2 := add_swap h.rcr hB (show Disjoint B (A ∪ X) by disj)
  have m1 : A ∪ B ∪ X = A ∪ (B ∪ X) := Finset.union_assoc _ _ _
  have m2 : A ∪ B ∪ X = B ∪ (A ∪ X) := by uni
  rw [show ρ A (A ∪ B ∪ X) = ρ A (A ∪ (B ∪ X)) by rw [m1],
    show ρ B (A ∪ B ∪ X) = ρ B (B ∪ (A ∪ X)) by rw [m2]]
  linarith

/-! ### Families of stochastically indifferent sets -/

private theorem exists_family (h : Hyps ρ) {C : Finset S} (hC : C.Nonempty) (F : Finset S)
    (n : ℕ) :
    ∃ T : ℕ → Finset S, (∀ i, (T i).Nonempty ∧ Disjoint (T i) F ∧ Indiff ρ (T i) C) ∧
      ((Finset.range n : Finset ℕ) : Set ℕ).PairwiseDisjoint T := by
  induction n with
  | zero =>
    obtain ⟨B, hB, hBF, -, hBC⟩ := exists_indiff h hC F
    exact ⟨fun _ => B, fun _ => ⟨hB, hBF, hBC⟩, by simp⟩
  | succ n ih =>
    obtain ⟨T, hT, hdisj⟩ := ih
    obtain ⟨B, hB, hBF, -, hBC⟩ := exists_indiff h hC (F ∪ (Finset.range n).biUnion T)
    have hBT : ∀ i < n, Disjoint B (T i) := fun i hi =>
      (Finset.disjoint_biUnion_right _ _ _).1 (Finset.disjoint_union_right.1 hBF).2 i
        (Finset.mem_range.2 hi)
    refine ⟨fun i => if i < n then T i else B, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hT i
      · exact ⟨hB, (Finset.disjoint_union_right.1 hBF).1, hBC⟩
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      simp only [Function.onFun]
      split_ifs with h1 h2 h2
      · exact hdisj (by simpa using h1) (by simpa using h2) hij
      · exact (hBT i h1).symm
      · exact hBT j h2
      · omega

private theorem family_member (h : Hyps ρ) {C : Finset S} {T : ℕ → Finset S} {I : Finset ℕ}
    (hT : ∀ i ∈ I, (T i).Nonempty ∧ Indiff ρ (T i) C) (hdisj : (I : Set ℕ).PairwiseDisjoint T)
    {i : ℕ} (hi : i ∈ I) : ρ (T i) (I.biUnion T) = 1 / I.card := by
  obtain ⟨x, hx⟩ := (hT i hi).1
  have hM : (I.biUnion T).Nonempty := ⟨x, Finset.mem_biUnion.2 ⟨i, hi, hx⟩⟩
  have heq : ∀ j ∈ I, ρ (T j) (I.biUnion T) = ρ (T i) (I.biUnion T) := by
    intro j hj
    by_cases hji : j = i
    · rw [hji]
    have hij : Disjoint (T i) (T j) := hdisj hi hj (Ne.symm hji)
    have hsplit : I.biUnion T = T i ∪ T j ∪ ((I.erase i).erase j).biUnion T := by
      ext y
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
      constructor
      · rintro ⟨k, hk, hy⟩
        by_cases hki : k = i
        · subst hki
          exact Or.inl (Or.inl hy)
        by_cases hkj : k = j
        · subst hkj
          exact Or.inl (Or.inr hy)
        exact Or.inr ⟨k, ⟨hkj, hki, hk⟩, hy⟩
      · rintro ((hy | hy) | ⟨k, ⟨-, -, hk⟩, hy⟩)
        · exact ⟨i, hi, hy⟩
        · exact ⟨j, hj, hy⟩
        · exact ⟨k, hk, hy⟩
    have hXi : Disjoint (((I.erase i).erase j).biUnion T) (T i) := by
      rw [Finset.disjoint_biUnion_left]
      intro k hk
      simp only [Finset.mem_erase] at hk
      exact hdisj hk.2.2 hi hk.2.1
    have hXj : Disjoint (((I.erase i).erase j).biUnion T) (T j) := by
      rw [Finset.disjoint_biUnion_left]
      intro k hk
      simp only [Finset.mem_erase] at hk
      exact hdisj hk.2.2 hj hk.1
    rw [hsplit]
    exact (menu_eq h (hT i hi).1 (hT j hj).1 hij
      (indiff_trans h (hT i hi).1 (hT i hi).2 (hT j hj).2.symm) hXi hXj).symm
  have hsum := rcr_biUnion h.rcr hM I T hdisj
  rw [h.rcr.self _ hM, Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
  rw [eq_div_iff hcard.ne']
  linarith

private theorem family_q (h : Hyps ρ) {C : Finset S} {T : ℕ → Finset S} {J K : Finset ℕ}
    (hT : ∀ i ∈ J ∪ K, (T i).Nonempty ∧ Indiff ρ (T i) C)
    (hdisj : ((J ∪ K : Finset ℕ) : Set ℕ).PairwiseDisjoint T) (hJK : Disjoint J K)
    (hJ : J.Nonempty) :
    ρ (J.biUnion T) (J.biUnion T ∪ K.biUnion T) = J.card / (J.card + K.card) := by
  obtain ⟨i, hi⟩ := hJ
  obtain ⟨x, hx⟩ := (hT i (Finset.mem_union_left K hi)).1
  have hM : ((J ∪ K).biUnion T).Nonempty :=
    ⟨x, Finset.mem_biUnion.2 ⟨i, Finset.mem_union_left K hi, hx⟩⟩
  rw [← Finset.union_biUnion, rcr_biUnion h.rcr hM J T (hdisj.subset (by simp)),
    Finset.sum_congr rfl fun j hj => family_member h hT hdisj (Finset.mem_union_left K hj),
    Finset.sum_const, nsmul_eq_mul, Finset.card_union_of_disjoint hJK]
  push_cast
  ring

/-! ### The value of a set -/

open scoped Classical in
private noncomputable def value (ρ : Finset S → Finset S → ℝ) (A₀ A : Finset S) : ℝ :=
  if hR : ∃ R : Finset S, R.Nonempty ∧ Disjoint R A ∧ Indiff ρ R A₀ then
    ρ A (A ∪ hR.choose) / ρ hR.choose (hR.choose ∪ A)
  else 0

private theorem exists_ref (h : Hyps ρ) {A₀ : Finset S} (hA₀ : A₀.Nonempty) (F : Finset S) :
    ∃ R : Finset S, R.Nonempty ∧ Disjoint R F ∧ Indiff ρ R A₀ := by
  obtain ⟨R, hR, hRF, -, hRA₀⟩ := exists_indiff h hA₀ F
  exact ⟨R, hR, hRF, hRA₀⟩

private theorem value_eq (h : Hyps ρ) {A₀ A R : Finset S} (hA : A.Nonempty) (hR : R.Nonempty)
    (hRA : Disjoint R A) (hRA₀ : Indiff ρ R A₀) :
    value ρ A₀ A = ρ A (A ∪ R) / ρ R (R ∪ A) := by
  have hex : ∃ R : Finset S, R.Nonempty ∧ Disjoint R A ∧ Indiff ρ R A₀ := ⟨R, hR, hRA, hRA₀⟩
  unfold value
  split
  · rename_i hex'
    obtain ⟨hR', hR'A, hR'A₀⟩ := hex'.choose_spec
    have hRR' : Indiff ρ hex'.choose R := indiff_trans h hR' hR'A₀ hRA₀.symm
    have k1 := Indiff.context h.rcr hRR' hA (by disj)
    have k2 := add_swap h.rcr hA hR'A.symm
    have k3 := add_swap h.rcr hA hRA.symm
    rw [k1, show ρ hex'.choose (hex'.choose ∪ A) = ρ R (R ∪ A) by linarith]
  · exact absurd hex ‹_›

private theorem value_eq_odds (h : Hyps ρ) {A₀ A R : Finset S} (hA : A.Nonempty)
    (hR : R.Nonempty) (hRA : Disjoint R A) (hRA₀ : Indiff ρ R A₀) :
    value ρ A₀ A = ρ A (A ∪ R) / (1 - ρ A (A ∪ R)) := by
  rw [value_eq h hA hR hRA hRA₀]
  congr 1
  linarith [add_swap h.rcr hA hRA.symm]

private theorem value_pos (h : Hyps ρ) {A₀ A : Finset S} (hA₀ : A₀.Nonempty)
    (hA : A.Nonempty) : 0 < value ρ A₀ A := by
  obtain ⟨R, hR, hRA, hRA₀⟩ := exists_ref h hA₀ A
  rw [value_eq h hA hR hRA hRA₀]
  exact div_pos (q_pos h hA hR hRA.symm) (q_pos h hR hA hRA)

private theorem odds_lt_odds {p p' : ℝ} (hlt : p' < p) (hp : p < 1) :
    p' / (1 - p') < p / (1 - p) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem q_le_of_value_le (h : Hyps ρ) {A₀ A A' B : Finset S} (hA₀ : A₀.Nonempty)
    (hA : A.Nonempty) (hA' : A'.Nonempty) (hB : B.Nonempty) (hBA : Disjoint B (A ∪ A'))
    (hle : value ρ A₀ A ≤ value ρ A₀ A') : ρ A (A ∪ B) ≤ ρ A' (A' ∪ B) := by
  obtain ⟨R, hR, hRF, hRA₀⟩ := exists_ref h hA₀ (A ∪ A')
  have hRA : Disjoint R A := by disj
  have hRA' : Disjoint R A' := by disj
  have hpR : ρ A (A ∪ R) ≤ ρ A' (A' ∪ R) := by
    refine le_of_not_gt fun hlt => ?_
    rw [value_eq_odds h hA hR hRA hRA₀, value_eq_odds h hA' hR hRA' hRA₀] at hle
    exact absurd hle (not_le.2 (odds_lt_odds hlt (q_lt_one h hA hR hRA.symm)))
  exact h.indep A' A R B hR hB (by disj) hpR

private theorem indiff_of_value_eq (h : Hyps ρ) {A₀ A A' : Finset S} (hA₀ : A₀.Nonempty)
    (hA : A.Nonempty) (hA' : A'.Nonempty) (heq : value ρ A₀ A = value ρ A₀ A') :
    Indiff ρ A A' := by
  obtain ⟨R, hR, hRF, hRA₀⟩ := exists_ref h hA₀ (A ∪ A')
  have hRA : Disjoint R A := by disj
  have hRA' : Disjoint R A' := by disj
  refine indiff_of_eq h hR (by disj) ?_
  rw [value_eq_odds h hA hR hRA hRA₀, value_eq_odds h hA' hR hRA' hRA₀] at heq
  rcases lt_trichotomy (ρ A (A ∪ R)) (ρ A' (A' ∪ R)) with hlt | heq' | hgt
  · exact absurd heq (odds_lt_odds hlt (q_lt_one h hA' hR hRA'.symm)).ne
  · exact heq'
  · exact absurd heq (odds_lt_odds hgt (q_lt_one h hA hR hRA.symm)).ne'

private theorem value_eq_of_indiff (h : Hyps ρ) {A₀ A A' : Finset S} (hA₀ : A₀.Nonempty)
    (hA : A.Nonempty) (hA' : A'.Nonempty) (hE : Indiff ρ A A') :
    value ρ A₀ A = value ρ A₀ A' := by
  obtain ⟨R, hR, hRF, hRA₀⟩ := exists_ref h hA₀ (A ∪ A')
  rw [value_eq_odds h hA hR (by disj) hRA₀, value_eq_odds h hA' hR (by disj) hRA₀,
    hE R hR (by disj)]

private theorem exists_value (h : Hyps ρ) {A₀ : Finset S} (hA₀ : A₀.Nonempty) (F : Finset S)
    {t : ℝ} (ht : 0 < t) : ∃ B : Finset S, B.Nonempty ∧ Disjoint B F ∧ value ρ A₀ B = t := by
  obtain ⟨R, hR, hRF, hRA₀⟩ := exists_ref h hA₀ F
  obtain ⟨B, hB, hBF, hBR, hRB⟩ := exists_disjoint_eq h hR F (δ := 1 / (1 + t))
    (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  refine ⟨B, hB, hBF, ?_⟩
  have hs := add_swap h.rcr hB hBR
  rw [value_eq h hB hR hBR.symm hRA₀, hRB, show ρ B (B ∪ R) = 1 - 1 / (1 + t) by linarith]
  field_simp
  ring

private theorem disjoint_biUnion_of {T : ℕ → Finset S} {N : ℕ}
    (hdisj : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint T) {J K : Finset ℕ}
    (hJ : J ⊆ Finset.range N) (hK : K ⊆ Finset.range N) (hJK : Disjoint J K) :
    Disjoint (J.biUnion T) (K.biUnion T) := by
  rw [Finset.disjoint_biUnion_left]
  intro i hi
  rw [Finset.disjoint_biUnion_right]
  intro j hj
  exact hdisj (Finset.mem_coe.2 (hJ hi)) (Finset.mem_coe.2 (hK hj))
    (by rintro rfl; exact Finset.disjoint_left.1 hJK hi hj)

/-- The two-set formula for values with a common denominator. -/
private theorem q_eq_of_value_nat (h : Hyps ρ) {A₀ A B : Finset S} (hA₀ : A₀.Nonempty)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) {m k n : ℕ} (hm : 0 < m)
    (hk : 0 < k) (hn : 0 < n) (hvA : value ρ A₀ A = m / n) (hvB : value ρ A₀ B = k / n) :
    ρ A (A ∪ B) = m / (m + k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨C, hC, -, hvC⟩ := exists_value h hA₀ ∅ (t := 1 / n) (by positivity)
  obtain ⟨T, hT, hdisj⟩ := exists_family h hC (A ∪ B) (m + k + n)
  have hTI : ∀ I : Finset ℕ, ∀ i ∈ I, (T i).Nonempty ∧ Indiff ρ (T i) C :=
    fun _ i _ => ⟨(hT i).1, (hT i).2.2⟩
  have hsub : ∀ I : Finset ℕ, I ⊆ Finset.range (m + k + n) → (I : Set ℕ).PairwiseDisjoint T :=
    fun I hI => hdisj.subset (Finset.coe_subset.2 hI)
  set J := Finset.range m with hJdef
  set K := Finset.Ico m (m + k) with hKdef
  set L := Finset.Ico (m + k) (m + k + n) with hLdef
  have hJs : J ⊆ Finset.range (m + k + n) := by
    intro x; simp only [hJdef, Finset.mem_range]; omega
  have hKs : K ⊆ Finset.range (m + k + n) := by
    intro x; simp only [hKdef, Finset.mem_Ico, Finset.mem_range]; omega
  have hLs : L ⊆ Finset.range (m + k + n) := by
    intro x; simp only [hLdef, Finset.mem_Ico, Finset.mem_range]; omega
  have hJK : Disjoint J K := Finset.disjoint_left.2 fun x hx hx' => by
    simp only [hJdef, hKdef, Finset.mem_range, Finset.mem_Ico] at hx hx'; omega
  have hJL : Disjoint J L := Finset.disjoint_left.2 fun x hx hx' => by
    simp only [hJdef, hLdef, Finset.mem_range, Finset.mem_Ico] at hx hx'; omega
  have hKL : Disjoint K L := Finset.disjoint_left.2 fun x hx hx' => by
    simp only [hKdef, hLdef, Finset.mem_Ico] at hx hx'; omega
  have hJne : J.Nonempty := ⟨0, by simp [hJdef, hm]⟩
  have hKne : K.Nonempty := ⟨m, by simp [hKdef, hk]⟩
  have hLne : L.Nonempty := ⟨m + k, by simp [hLdef, hn]⟩
  have hJc : (J.card : ℝ) = m := by simp [hJdef]
  have hKc : (K.card : ℝ) = k := by simp [hKdef]
  have hLc : (L.card : ℝ) = n := by simp [hLdef]
  have hU : ∀ I : Finset ℕ, I.Nonempty → (I.biUnion T).Nonempty := fun I ⟨i, hi⟩ =>
    let ⟨x, hx⟩ := (hT i).1
    ⟨x, Finset.mem_biUnion.2 ⟨i, hi, hx⟩⟩
  have hUF : ∀ I : Finset ℕ, Disjoint (I.biUnion T) (A ∪ B) := fun I => by
    rw [Finset.disjoint_biUnion_left]
    exact fun i _ => (hT i).2.1
  -- the last `n` members together are a reference
  have h0J : (0 : ℕ) ∈ J := by simp [hJdef, hm]
  have h0L : Disjoint ({0} : Finset ℕ) L :=
    Finset.disjoint_singleton_left.2 (by simp only [hLdef, Finset.mem_Ico]; omega)
  have h0s : ({0} : Finset ℕ) ⊆ Finset.range (m + k + n) :=
    Finset.singleton_subset_iff.2 (Finset.mem_range.2 (by omega))
  obtain ⟨R₀, hR₀, hR₀F, hR₀A₀⟩ := exists_ref h hA₀ (T 0)
  have hv0 : value ρ A₀ (T 0) = 1 / n :=
    (value_eq_of_indiff h hA₀ (hT 0).1 hC (hT 0).2.2).trans hvC
  have hp0 : ρ (T 0) (T 0 ∪ R₀) = 1 / (1 + n) := by
    rw [value_eq_odds h (hT 0).1 hR₀ hR₀F hR₀A₀] at hv0
    have h1 := q_lt_one h (hT 0).1 hR₀ hR₀F.symm
    rw [div_eq_div_iff (by linarith) hn'.ne'] at hv0
    field_simp
    linarith
  have hqW : ρ (T 0) (T 0 ∪ L.biUnion T) = 1 / (1 + n) := by
    have := family_q h (C := C) (J := {0}) (K := L) (hTI _) (hsub _ (Finset.union_subset h0s hLs))
      h0L (Finset.singleton_nonempty 0)
    rw [Finset.singleton_biUnion] at this
    rw [this, hLc]
    simp
  have hWR₀ : Indiff ρ (L.biUnion T) R₀ := by
    have hd : Disjoint (T 0) (L.biUnion T) := by
      have := disjoint_biUnion_of hdisj h0s hLs h0L
      rwa [Finset.singleton_biUnion] at this
    exact indiff_of_context h (hT 0).1 (Finset.disjoint_union_right.2 ⟨hd, hR₀F.symm⟩)
      (hqW.trans hp0.symm)
  have hWA₀ : Indiff ρ (L.biUnion T) A₀ := indiff_trans h (hU L hLne) hWR₀ hR₀A₀
  -- values of unions of members
  have hval : ∀ I : Finset ℕ, I ⊆ Finset.range (m + k + n) → Disjoint I L → I.Nonempty →
      value ρ A₀ (I.biUnion T) = I.card / n := by
    intro I hI hIL hIne
    have hd := disjoint_biUnion_of hdisj hLs hI hIL.symm
    rw [value_eq h (hU I hIne) (hU L hLne) hd hWA₀,
      family_q h (C := C) (hTI _) (hsub _ (Finset.union_subset hI hLs)) hIL hIne,
      family_q h (C := C) (hTI _) (hsub _ (Finset.union_subset hLs hI)) hIL.symm hLne, hLc]
    have : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.2 hIne
    field_simp
    ring
  have hvU : value ρ A₀ (J.biUnion T) = m / n := by rw [hval J hJs hJL hJne, hJc]
  have hvU' : value ρ A₀ (K.biUnion T) = k / n := by rw [hval K hKs hKL hKne, hKc]
  have hAU : Indiff ρ A (J.biUnion T) :=
    indiff_of_value_eq h hA₀ hA (hU J hJne) (hvA.trans hvU.symm)
  have hBU : Indiff ρ B (K.biUnion T) :=
    indiff_of_value_eq h hA₀ hB (hU K hKne) (hvB.trans hvU'.symm)
  have hdJK := disjoint_biUnion_of hdisj hJs hKs hJK
  have hUA := hUF J
  have hU'A := hUF K
  rw [hAU B hB (by disj), Indiff.context h.rcr hBU (hU J hJne) (by disj),
    family_q h (C := C) (hTI _) (hsub _ (Finset.union_subset hJs hKs)) hJK hJne, hJc, hKc]

private theorem exists_common_den {r s : ℚ} (hr : 0 < r) (hs : 0 < s) :
    ∃ m k n : ℕ, 0 < m ∧ 0 < k ∧ 0 < n ∧ (r : ℝ) = m / n ∧ (s : ℝ) = k / n := by
  have hrn : 0 < r.num := Rat.num_pos.2 hr
  have hsn : 0 < s.num := Rat.num_pos.2 hs
  have hr' : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hrn.le]
  have hs' : ((s.num.toNat : ℕ) : ℝ) = (s.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hsn.le]
  have hrd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hsd : (0 : ℝ) < s.den := by exact_mod_cast s.den_pos
  refine ⟨r.num.toNat * s.den, s.num.toNat * r.den, r.den * s.den,
    Nat.mul_pos (by omega) s.den_pos, Nat.mul_pos (by omega) r.den_pos,
    Nat.mul_pos r.den_pos s.den_pos, ?_, ?_⟩
  · rw [Rat.cast_def]
    push_cast [hr']
    field_simp
  · rw [Rat.cast_def]
    push_cast [hs']
    field_simp

private theorem q_eq_of_value_rat (h : Hyps ρ) {A₀ A B : Finset S} (hA₀ : A₀.Nonempty)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) {r s : ℚ} (hr : 0 < r)
    (hs : 0 < s) (hvA : value ρ A₀ A = r) (hvB : value ρ A₀ B = s) :
    ρ A (A ∪ B) = r / (r + s) := by
  obtain ⟨m, k, n, hm, hk, hn, hrm, hsk⟩ := exists_common_den hr hs
  rw [q_eq_of_value_nat h hA₀ hA hB hAB hm hk hn (hvA.trans hrm) (hvB.trans hsk), hrm, hsk]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-- The two-set formula: `A` is chosen from `A ∪ B` with probability `V(A) / (V(A) + V(B))`. -/
private theorem q_eq_value (h : Hyps ρ) {A₀ A B : Finset S} (hA₀ : A₀.Nonempty)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) :
    ρ A (A ∪ B) = value ρ A₀ A / (value ρ A₀ A + value ρ A₀ B) := by
  have hx0 := value_pos h hA₀ hA
  have hy0 := value_pos h hA₀ hB
  have hL0 := q_pos h hA hB hAB
  have hL1 := q_lt_one h hA hB hAB
  set x := value ρ A₀ A with hx
  set y := value ρ A₀ B with hy
  set L := ρ A (A ∪ B) with hL
  -- sets of prescribed rational values bound `L`
  have bound : ∀ r s : ℚ, 0 < r → 0 < s →
      ∃ C D : Finset S, C.Nonempty ∧ D.Nonempty ∧ Disjoint C (A ∪ B) ∧ Disjoint D (A ∪ B ∪ C) ∧
        value ρ A₀ C = r ∧ value ρ A₀ D = s ∧ ρ C (C ∪ D) = r / (r + s) := by
    intro r s hr hs
    obtain ⟨C, hC, hCF, hvC⟩ := exists_value h hA₀ (A ∪ B) (t := r) (by exact_mod_cast hr)
    obtain ⟨D, hD, hDF, hvD⟩ := exists_value h hA₀ (A ∪ B ∪ C) (t := s) (by exact_mod_cast hs)
    exact ⟨C, D, hC, hD, hCF, hDF, hvC, hvD,
      q_eq_of_value_rat h hA₀ hC hD (by disj) hr hs hvC hvD⟩
  apply le_antisymm
  · -- `L ≤ x / (x + y)`
    refine le_of_not_gt fun hlt => ?_
    rw [div_lt_iff₀ (by positivity)] at hlt
    obtain ⟨r, hxr, hry⟩ := exists_rat_btwn (show x < L * y / (1 - L) by
      rw [lt_div_iff₀ (by linarith)]; linarith)
    have hr0 : (0 : ℝ) < r := lt_trans hx0 hxr
    obtain ⟨s, hrs, hsy⟩ := exists_rat_btwn (show (1 - L) * r / L < y by
      rw [div_lt_iff₀ hL0]; rw [lt_div_iff₀ (by linarith)] at hry; linarith)
    have hs0 : (0 : ℝ) < s := lt_trans (by positivity) hrs
    obtain ⟨C, D, hC, hD, hCF, hDF, hvC, hvD, hCD⟩ :=
      bound r s (by exact_mod_cast hr0) (by exact_mod_cast hs0)
    have k1 : ρ A (A ∪ D) ≤ ρ C (C ∪ D) :=
      q_le_of_value_le h hA₀ hA hC hD (by disj) (by rw [hvC]; exact hxr.le)
    have k2 : ρ D (D ∪ A) ≤ ρ B (B ∪ A) :=
      q_le_of_value_le h hA₀ hD hB hA (by disj) (by rw [hvD]; exact hsy.le)
    have k3 := add_swap h.rcr hA (show Disjoint A D by disj)
    have k4 := add_swap h.rcr hA hAB
    rw [div_lt_iff₀ hL0] at hrs
    have : ρ C (C ∪ D) < L := by
      rw [hCD, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- `x / (x + y) ≤ L`
    refine le_of_not_gt fun hlt => ?_
    rw [lt_div_iff₀ (by positivity)] at hlt
    obtain ⟨s, hys, hsx⟩ := exists_rat_btwn (show y < (1 - L) * x / L by
      rw [lt_div_iff₀ hL0]; linarith)
    have hs0 : (0 : ℝ) < s := lt_trans hy0 hys
    obtain ⟨r, hrs, hrx⟩ := exists_rat_btwn (show L * s / (1 - L) < x by
      rw [div_lt_iff₀ (by linarith)]; rw [lt_div_iff₀ hL0] at hsx; linarith)
    have hr0 : (0 : ℝ) < r := lt_trans (by positivity) hrs
    obtain ⟨C, D, hC, hD, hCF, hDF, hvC, hvD, hCD⟩ :=
      bound r s (by exact_mod_cast hr0) (by exact_mod_cast hs0)
    have k1 : ρ C (C ∪ D) ≤ ρ A (A ∪ D) :=
      q_le_of_value_le h hA₀ hC hA hD (by disj) (by rw [hvC]; exact hrx.le)
    have k2 : ρ B (B ∪ A) ≤ ρ D (D ∪ A) :=
      q_le_of_value_le h hA₀ hB hD hA (by disj) (by rw [hvD]; exact hys.le)
    have k3 := add_swap h.rcr hA (show Disjoint A D by disj)
    have k4 := add_swap h.rcr hA hAB
    rw [div_lt_iff₀ (by linarith)] at hrs
    have : L < ρ C (C ∪ D) := by
      rw [hCD, lt_div_iff₀ (by positivity)]
      nlinarith
    linarith

/-- The value is additive over disjoint sets. -/
private theorem value_union (h : Hyps ρ) {A₀ A B : Finset S} (hA₀ : A₀.Nonempty)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) :
    value ρ A₀ (A ∪ B) = value ρ A₀ A + value ρ A₀ B := by
  have ha := value_pos h hA₀ hA
  have hb := value_pos h hA₀ hB
  obtain ⟨C, hC, hCF, hvC⟩ := exists_value h hA₀ (A ∪ B) hb
  obtain ⟨E, hE, hEF, hvE⟩ := exists_value h hA₀ (A ∪ B ∪ C) hb
  have hBC : Indiff ρ B C := indiff_of_value_eq h hA₀ hB hC hvC.symm
  have hBE : Indiff ρ B E := indiff_of_value_eq h hA₀ hB hE hvE.symm
  -- `V(C ∪ E) = 2 V(B)`, from the menu `B ∪ C ∪ E`
  have hM3 : (B ∪ C ∪ E).Nonempty :=
    Finset.union_nonempty.2 (Or.inl (Finset.union_nonempty.2 (Or.inl hB)))
  have t1 := menu_eq h hB hC (by disj) hBC (show Disjoint E B by disj)
    (show Disjoint E C by disj)
  have t2 := menu_eq h hB hE (by disj) hBE (show Disjoint C B by disj)
    (show Disjoint C E by disj)
  rw [show B ∪ E ∪ C = B ∪ C ∪ E by uni] at t2
  have tsum : ρ B (B ∪ C ∪ E) + ρ C (B ∪ C ∪ E) + ρ E (B ∪ C ∪ E) = 1 := by
    rw [← h.rcr.add B C _ hM3 (by disj), ← h.rcr.add _ E _ hM3 (by disj), h.rcr.self _ hM3]
  have hCEne : (C ∪ E).Nonempty := Finset.union_nonempty.2 (Or.inl hC)
  have t3 := q_eq_value h hA₀ hB hCEne (show Disjoint B (C ∪ E) by disj)
  rw [show B ∪ (C ∪ E) = B ∪ C ∪ E from (Finset.union_assoc _ _ _).symm] at t3
  have hvCE := value_pos h hA₀ hCEne
  have hCE2 : value ρ A₀ (C ∪ E) = 2 * value ρ A₀ B := by
    rw [show ρ B (B ∪ C ∪ E) = 1 / 3 by linarith] at t3
    field_simp at t3
    linarith
  have hBCne : (B ∪ C).Nonempty := Finset.union_nonempty.2 (Or.inl hB)
  have hBCv : value ρ A₀ (B ∪ C) = 2 * value ρ A₀ B := by
    rw [value_eq_of_indiff h hA₀ hBCne (Finset.union_nonempty.2 (Or.inl hE))
      (indiff_union h hB hE hBE hC (by disj)), Finset.union_comm E C, hCE2]
  -- the menu `A ∪ B ∪ C`
  have hM : (A ∪ B ∪ C).Nonempty :=
    Finset.union_nonempty.2 (Or.inl (Finset.union_nonempty.2 (Or.inl hA)))
  have u1 := menu_eq h hB hC (by disj) hBC (show Disjoint A B by disj)
    (show Disjoint A C by disj)
  rw [show B ∪ C ∪ A = A ∪ B ∪ C by uni] at u1
  have usum : ρ A (A ∪ B ∪ C) + ρ B (A ∪ B ∪ C) + ρ C (A ∪ B ∪ C) = 1 := by
    rw [← h.rcr.add A B _ hM hAB, ← h.rcr.add _ C _ hM (by disj), h.rcr.self _ hM]
  have u2 := q_eq_value h hA₀ hA hBCne (show Disjoint A (B ∪ C) by disj)
  rw [show A ∪ (B ∪ C) = A ∪ B ∪ C from (Finset.union_assoc _ _ _).symm, hBCv] at u2
  have hABne : (A ∪ B).Nonempty := Finset.union_nonempty.2 (Or.inl hA)
  have u3 := q_eq_value h hA₀ hC hABne (show Disjoint C (A ∪ B) by disj)
  rw [show C ∪ (A ∪ B) = A ∪ B ∪ C by uni, hvC] at u3
  have hz := value_pos h hA₀ hABne
  rw [u1, u2, u3] at usum
  field_simp at usum
  nlinarith

private theorem value_eq_sum (h : Hyps ρ) {A₀ : Finset S} (hA₀ : A₀.Nonempty) {A : Finset S}
    (hA : A.Nonempty) : value ρ A₀ A = ∑ s ∈ A, value ρ A₀ {s} := by
  refine Finset.Nonempty.cons_induction
    (motive := fun A _ => value ρ A₀ A = ∑ s ∈ A, value ρ A₀ {s}) (fun a => by simp)
    (fun a s ha hs ih => ?_) hA
  rw [Finset.cons_eq_insert, Finset.sum_insert ha, Finset.insert_eq,
    value_union h hA₀ (Finset.singleton_nonempty a) hs (Finset.disjoint_singleton_left.2 ha), ih]

private theorem isLuceRule_of_hyps (h : Hyps ρ) : IsLuceRule ρ := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · exact ⟨fun _ => 1, fun _ => one_pos, fun _ s => isEmptyElim s⟩
  have hA₀ : ({s₀} : Finset S).Nonempty := Finset.singleton_nonempty s₀
  refine ⟨fun s => value ρ {s₀} {s}, fun s => value_pos h hA₀ (Finset.singleton_nonempty s),
    fun A s hs => ?_⟩
  change ρ {s} A = value ρ {s₀} {s} / ∑ t ∈ A, value ρ {s₀} {t}
  have hvs := value_pos h hA₀ (Finset.singleton_nonempty s)
  rcases (A.erase s).eq_empty_or_nonempty with he | hne
  · have hA : A = {s} := by
      rw [← Finset.insert_erase hs, he]
      simp
    subst hA
    rw [h.rcr.self _ (Finset.singleton_nonempty s), Finset.sum_singleton, div_self hvs.ne']
  · have hAs : {s} ∪ A.erase s = A := by rw [← Finset.insert_eq, Finset.insert_erase hs]
    have hq := q_eq_value h hA₀ (Finset.singleton_nonempty s) hne
      (Finset.disjoint_singleton_left.2 (Finset.notMem_erase s A))
    rw [hAs] at hq
    rw [hq, value_eq_sum h hA₀ hne, ← Finset.add_sum_erase A _ hs]

end Proof

/-- **Under richness, independence characterizes the Luce rule.** Let $S$ be a set of options
with decidable equality, and let $\rho$ assign a real number $\rho(B, A)$ to every pair of finite
sets $B, A \subseteq S$. Suppose that $\rho$ is a random choice rule: for every nonempty finite set
$A \subseteq S$, $0 \le \rho(B, A) \le 1$ for every finite set $B \subseteq S$,
$\rho(B \cup C, A) = \rho(B, A) + \rho(C, A)$ for all disjoint finite sets $B, C \subseteq S$, and
$\rho(A, A) = 1$. Suppose also that $\rho$ is rich: for every nonempty finite set $A \subseteq S$,
every finite set $C \subseteq S$ and every real number $\delta$ with $0 < \delta < 1$, there is a
finite set $B \subseteq S$ with $B \cap C = \emptyset$ and $\rho(A, A \cup B) = \delta$. Then
$\rho$ satisfies independence, that is, for all finite sets $A, B \subseteq S$ and all nonempty
finite sets $C, D \subseteq S$ with $(A \cup B) \cap (C \cup D) = \emptyset$ the inequality
$\rho(A, A \cup C) \ge \rho(B, B \cup C)$ implies $\rho(A, A \cup D) \ge \rho(B, B \cup D)$, if and
only if $\rho$ is a Luce rule, that is, there is a function $v : S \to \mathbb{R}$ with $v(s) > 0$
for every $s \in S$ and $\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$ for every finite set
$A \subseteq S$ and every $s \in A$.

Moreover, let $\rho$ assign a real number to every pair of finite subsets of $S$, whether or not
it is a random choice rule, and let $v, \hat v : S \to \mathbb{R}$ take positive values. If $v$
represents $\rho$, that is, $\rho(\{s\}, A) = v(s) / \sum_{t \in A} v(t)$ for every finite set
$A \subseteq S$ and every $s \in A$, then $\hat v$ represents $\rho$ if and only if
$\hat v = \alpha v$ for some real number $\alpha > 0$.

Source: [F. Gul, P. Natenzon and W. Pesendorfer, *Random choice as behavioral optimization*
(§2, Theorem 1 and the remark after it)][gul2014random], stated there for random choice
rules on any proper collection of sets; here for the finite subsets of $S$. -/
theorem satisfiesIndependence_iff_isLuceRule :
    (∀ ρ : Finset S → Finset S → ℝ, IsRandomChoiceRule ρ → IsRich ρ →
      (SatisfiesIndependence ρ ↔ IsLuceRule ρ)) ∧
    ∀ (ρ : Finset S → Finset S → ℝ) (v w : S → ℝ), (∀ s, 0 < v s) → (∀ s, 0 < w s) →
      LuceRepresents v ρ → (LuceRepresents w ρ ↔ ∃ α : ℝ, 0 < α ∧ ∀ s, w s = α * v s) :=
  ⟨fun _ hρ hR => ⟨fun hI => isLuceRule_of_hyps ⟨hρ, hI, hR⟩,
    satisfiesIndependence_of_isLuceRule hρ⟩,
   fun _ _ _ hv hw hrep => luceRepresents_iff hv hw hrep⟩

end Domains.Economics.StochasticChoice
