/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.SetNotation
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.VanDerWaerdenAP


/-!
# Progressions in piecewise syndetic integer sets

This module defines thick and piecewise syndetic sets in commutative semigroups and proves
that progression parameter pairs of a piecewise syndetic subset of the integers are
piecewise syndetic. The proof uses finite partition regularity, van der Waerden's theorem,
and affine maps with finite-index image.

Statements from Dibyendu De and Pintu Debnath, *Abundance of Arithmetic
Progressions in CR-Sets*, INTEGERS 25 (2025), Article A4 (arXiv:2211.12372).
-/

namespace MetaMathlibExt

@[expose] public section

section Largeness

variable {S : Type*} [AddCommSemigroup S]

/-- **Thick set in a commutative semigroup.** A subset $A$ of a commutative semigroup $(S, +)$ is
thick when for every finite set $E \subseteq S$ there is an $x \in S$ with $E + x \subseteq A$,
that is, $e + x \in A$ for every $e \in E$.

Source: De and Debnath, *Abundance of Arithmetic Progressions in CR-Sets*, INTEGERS
25 (2025), Article A4, Section 1 (definition of thick sets). -/
def IsAddThick (A : Set S) : Prop :=
  ∀ E : Finset S, ∃ x : S, ∀ e ∈ E, e + x ∈ A

/-- **Piecewise syndetic set in a commutative semigroup.** A subset $A$ of a commutative semigroup
$(S, +)$ is piecewise syndetic when there is a finite set $F \subseteq S$ such that the union
$\bigcup_{t \in F} (-t + A)$ is thick, where $-t + A = \{s \in S : t + s \in A\}$.

Source: De and Debnath, *Abundance of Arithmetic Progressions in CR-Sets*, INTEGERS
25 (2025), Article A4, Section 1 (definition of piecewise syndetic sets). -/
def IsAddPiecewiseSyndetic (A : Set S) : Prop :=
  ∃ F : Finset S, IsAddThick (⋃ t ∈ F, {s : S | t + s ∈ A})

end Largeness

private theorem ps_iff {G : Type*} [AddCommSemigroup G] {A : Set G} :
    IsAddPiecewiseSyndetic A ↔
      ∃ F : Finset G, ∀ E : Finset G, ∃ x : G, ∀ e ∈ E, ∃ t ∈ F, t + e + x ∈ A := by
  simp only [IsAddPiecewiseSyndetic, IsAddThick, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_prop, add_assoc]

private theorem ps_mono {G : Type*} [AddCommSemigroup G] {A B : Set G}
    (hA : IsAddPiecewiseSyndetic A) (hAB : A ⊆ B) : IsAddPiecewiseSyndetic B := by
  obtain ⟨F, hF⟩ := ps_iff.mp hA
  apply ps_iff.mpr
  refine ⟨F, ?_⟩
  intro E
  obtain ⟨x, hx⟩ := hF E
  exact ⟨x, fun e he => by
    obtain ⟨t, ht, h⟩ := hx e he
    exact ⟨t, ht, hAB h⟩⟩

private theorem ps_union {G : Type*} [AddCommSemigroup G] {A B : Set G}
    (h : IsAddPiecewiseSyndetic (A ∪ B)) :
    IsAddPiecewiseSyndetic A ∨ IsAddPiecewiseSyndetic B := by
  classical
  by_cases hA : IsAddPiecewiseSyndetic A
  · exact Or.inl hA
  right
  obtain ⟨F, hF⟩ := ps_iff.mp h
  have hbad : ∃ E : Finset G, ∀ x : G, ∃ e ∈ E, ∀ t ∈ F, t + e + x ∉ A := by
    have hnot : ¬ ∀ E : Finset G, ∃ x : G, ∀ e ∈ E, ∃ t ∈ F, t + e + x ∈ A :=
      fun hgood => hA (ps_iff.mpr ⟨F, hgood⟩)
    push Not at hnot
    exact hnot
  obtain ⟨E, hE⟩ := hbad
  apply ps_iff.mpr
  refine ⟨(F ×ˢ E).image (fun p => p.1 + p.2), ?_⟩
  intro H
  obtain ⟨x, hx⟩ := hF ((E ×ˢ H).image (fun p => p.1 + p.2))
  refine ⟨x, ?_⟩
  intro y hy
  obtain ⟨e, he, hne⟩ := hE (y + x)
  obtain ⟨t, ht, hab⟩ := hx (e + y) (Finset.mem_image.mpr
    ⟨(e, y), Finset.mem_product.mpr ⟨he, hy⟩, rfl⟩)
  refine ⟨t + e, Finset.mem_image.mpr
    ⟨(t, e), Finset.mem_product.mpr ⟨ht, he⟩, rfl⟩, ?_⟩
  have hn : t + (e + y) + x ∉ A := by
    simpa only [add_assoc] using hne t ht
  simpa only [add_assoc] using hab.resolve_left hn

private theorem ps_finite_union {G I : Type*} [AddCommSemigroup G]
    (F : Finset I) (A : I → Set G) (h : IsAddPiecewiseSyndetic (⋃ i ∈ F, A i)) :
    ∃ i ∈ F, IsAddPiecewiseSyndetic (A i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      obtain ⟨T, hT⟩ := ps_iff.mp h
      obtain ⟨x, hx⟩ := hT ∅
      obtain ⟨y, hy⟩ := hT {x}
      obtain ⟨t, ht, hfalse⟩ := hy x (Finset.mem_singleton_self x)
      simp at hfalse
  | @insert i F hi ih =>
      have hu : (⋃ j ∈ insert i F, A j) = A i ∪ ⋃ j ∈ F, A j := by
        simp
      rw [hu] at h
      rcases ps_union h with h | h
      · exact ⟨i, Finset.mem_insert_self i F, h⟩
      · obtain ⟨j, hj, hAj⟩ := ih h
        exact ⟨j, Finset.mem_insert_of_mem hj, hAj⟩

private theorem thick_ps {G : Type*} [AddCommMonoid G] {A : Set G}
    (h : IsAddThick A) : IsAddPiecewiseSyndetic A := by
  apply ps_iff.mpr
  refine ⟨{0}, ?_⟩
  intro E
  obtain ⟨x, hx⟩ := h E
  exact ⟨x, fun e he => ⟨0, Finset.mem_singleton_self 0, by simpa using hx e he⟩⟩

private theorem ps_affine {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {A : Set G} {B : Set H} (hA : IsAddPiecewiseSyndetic A) (f : G →+ H)
    (c : H) (R : Finset H) (hR : ∀ y : H, ∃ r ∈ R, ∃ z : G, y = r + f z)
    (hf : ∀ z ∈ A, f z + c ∈ B) : IsAddPiecewiseSyndetic B := by
  classical
  obtain ⟨F, hF⟩ := ps_iff.mp hA
  choose r hr z hz using hR
  apply ps_iff.mpr
  refine ⟨(F ×ˢ R).image (fun p => f p.1 - p.2 + c), ?_⟩
  intro E
  obtain ⟨x, hx⟩ := hF (E.image z)
  refine ⟨f x, ?_⟩
  intro e he
  obtain ⟨t, ht, htz⟩ := hx (z e) (Finset.mem_image_of_mem z he)
  refine ⟨f t - r e + c, Finset.mem_image.mpr
    ⟨(t, r e), Finset.mem_product.mpr ⟨ht, hr e⟩, rfl⟩, ?_⟩
  have heq : (f t - r e + c) + e + f x = f (t + z e + x) + c := by
    conv_lhs => enter [1, 2]; rw [hz e]
    simp only [map_add]
    abel
  rw [heq]
  exact hf _ htz

private theorem ps_progression_map {A B : Set (ℤ × ℤ)}
    (hA : IsAddPiecewiseSyndetic A) (a d : ℕ) (hd : 0 < d) (t : ℤ)
    (h : ∀ p ∈ A, (p.1 + a * p.2 + t, d * p.2) ∈ B) :
    IsAddPiecewiseSyndetic B := by
  classical
  let f : (ℤ × ℤ) →+ (ℤ × ℤ) :=
    { toFun := fun p => (p.1 + a * p.2, d * p.2)
      map_zero' := by simp
      map_add' := by intro p q; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring }
  let R := (Finset.Ico 0 (d : ℤ)).image (fun r => ((0 : ℤ), r))
  apply ps_affine hA f (t, 0) R
  · intro y
    refine ⟨(0, y.2 % d), Finset.mem_image.mpr ⟨y.2 % d, ?_, rfl⟩,
      (y.1 - a * (y.2 / d), y.2 / d), ?_⟩
    · exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega),
        Int.emod_lt_of_pos _ (by omega)⟩
    · ext
      · dsimp [f]
        ring
      · dsimp [f]
        exact (Int.emod_add_mul_ediv y.2 d).symm
  · intro p hp
    simpa [f] using h p hp

private theorem thick_progressions {T : Set ℤ} (hT : IsAddThick T) (N : ℕ) :
    IsAddThick {p : ℤ × ℤ | ∀ i ≤ N, p.1 + i * p.2 ∈ T} := by
  classical
  intro E
  let H := (E ×ˢ Finset.range (N + 1)).image (fun q => q.1.1 + (q.2 : ℤ) * q.1.2)
  obtain ⟨x, hx⟩ := hT H
  refine ⟨(x, 0), ?_⟩
  intro p hp i hi
  have hmem : p.1 + i * p.2 ∈ H := Finset.mem_image.mpr
    ⟨(p, i), Finset.mem_product.mpr ⟨hp, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  simpa [add_assoc, add_left_comm, add_comm] using hx _ hmem

/-- **Furstenberg–Glasner theorem on progressions in piecewise syndetic sets.** If
$S \subseteq \mathbb{Z}$ is piecewise syndetic, then for every natural number $k$ the set of pairs
$(a, d) \in \mathbb{Z} \times \mathbb{Z}$ such that $a + i d \in S$ for all $i = 0, 1, \dots, k$
is piecewise syndetic in $\mathbb{Z} \times \mathbb{Z}$.

The paper takes $k \ge 1$; the case $k = 0$ is included.

Source: De and Debnath, *Abundance of Arithmetic Progressions in CR-Sets*, INTEGERS
25 (2025), Article A4, Theorem 1 (`integers-2025-A4-thm-1`). -/
public theorem IsAddPiecewiseSyndetic.arithmeticProgressions_int {S : Set ℤ}
    (hS : IsAddPiecewiseSyndetic S) (k : ℕ) :
    IsAddPiecewiseSyndetic {p : ℤ × ℤ | ∀ i ≤ k, p.1 + i * p.2 ∈ S}
    := by
  classical
  obtain ⟨F, hF⟩ := hS
  have hpos : 0 < F.card := by
    obtain ⟨x, hx⟩ := hF {0}
    have h := hx 0 (Finset.mem_singleton_self 0)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at h
    obtain ⟨t, ht, _⟩ := h
    exact Finset.card_pos.mpr ⟨t, ht⟩
  obtain ⟨N, hN⟩ := vanDerWaerden F.card (k + 2) hpos (by omega)
  let P : Set (ℤ × ℤ) := {p | ∀ i ≤ N, p.1 + i * p.2 ∈ ⋃ t ∈ F, {s | t + s ∈ S}}
  let J := (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))) ×ˢ F).filter
    (fun q => 0 < q.1.2)
  let C : (ℕ × ℕ) × ℤ → Set (ℤ × ℤ) := fun q =>
    {p | ∀ i ≤ k, p.1 + q.1.1 * p.2 + q.2 + i * (q.1.2 * p.2) ∈ S}
  have hcover : P ⊆ ⋃ q ∈ J, C q := by
    intro p hp
    have hm : ∀ m : {m : ℕ // 1 ≤ m ∧ m ≤ N},
        ∃ t ∈ F, t + (p.1 + m.val * p.2) ∈ S := by
      intro m
      simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hp m.val m.property.2
    choose col hcol hcolS using hm
    let c : {m : ℕ // 1 ≤ m ∧ m ≤ N} → Fin F.card :=
      fun m => F.equivFin ⟨col m, hcol m⟩
    obtain ⟨a, d, ha, hd, hb, hmono⟩ := hN c
    have hb' : a + (k + 1) * d ≤ N := by simpa using hb
    have haN : a ≤ N := by omega
    have hdN : d ≤ N := le_trans (Nat.le_mul_of_pos_left d (by omega : 0 < k + 1))
      (by omega)
    let t := col ⟨a, ha, haN⟩
    have ht : t ∈ F := hcol _
    have hJ : ((a, d), t) ∈ J := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change a < N + 1; omega),
          Finset.mem_range.mpr (by change d < N + 1; omega)⟩, ht⟩, hd⟩
    apply Set.mem_iUnion.mpr
    refine ⟨((a, d), t), Set.mem_iUnion.mpr ⟨hJ, ?_⟩⟩
    intro i hi
    have hi1 : 1 ≤ a + i * d := by omega
    have hiN : a + i * d ≤ N := by
      have himul := Nat.mul_le_mul_right d (show i ≤ k + 1 by omega)
      omega
    have hc : col ⟨a + i * d, hi1, hiN⟩ = t := by
      exact congrArg Subtype.val (F.equivFin.injective
        (hmono i (by omega) hi1 hiN ⟨ha, haN⟩))
    have hterm := hcolS ⟨a + i * d, hi1, hiN⟩
    rw [hc] at hterm
    change p.1 + (a : ℤ) * p.2 + t + (i : ℤ) * ((d : ℤ) * p.2) ∈ S
    convert hterm using 1
    simp only [Nat.cast_add, Nat.cast_mul]
    ring
  have hU := ps_mono (thick_ps (thick_progressions hF N)) hcover
  obtain ⟨q, hq, hC⟩ := ps_finite_union J C hU
  have hd : 0 < q.1.2 := (Finset.mem_filter.mp hq).2
  apply ps_progression_map hC q.1.1 q.1.2 hd q.2
  intro p hp
  exact hp

end

end MetaMathlibExt
