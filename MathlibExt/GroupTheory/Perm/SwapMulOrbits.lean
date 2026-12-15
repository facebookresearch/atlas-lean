/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
public import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith

/-!
# Orbits of a permutation refined by an equivalence relation

Tools for counting the orbits of permutations built from transpositions, with the number of
cycles `cycleQuotientCount` (fixed points included) and the transposition steps
`cycleQuotientCount_swap_mul_of_sameCycle` and `cycleQuotientCount_swap_mul_of_not_sameCycle`.

## Main results

* `Equiv.Perm.cycleQuotientCount_conj`, `Equiv.Perm.cycleQuotientCount_mul_comm`: conjugate
  permutations, and `π * g` and `g * π`, have the same number of cycles.
* `Setoid.mergePair`, `Setoid.numClasses`: merging the classes of two points of an equivalence
  relation, and the number of classes.
* `Equiv.Perm.swap_mul_step`: when the orbits of `π` refine the classes of `r`, the orbits of
  `swap x y * π` refine the classes of `r` with the classes of `x` and `y` merged, and the
  numbers of orbits and of classes change accordingly.
* `Setoid.numClassesOn`: the number of classes meeting a set, with splitting and transport lemmas.
* `Equiv.Perm.length_filter_orbitMin`, `Equiv.Perm.card_sameCycle_eq_minimalPeriod`: counting
  orbits by their least elements, and the size of an orbit.
-/

@[expose] public section

namespace Equiv.Perm

open MetaMathlibExt (cycleQuotientCount cycleQuotientCount_inv
  cycleQuotientCount_swap_mul_of_sameCycle cycleQuotientCount_swap_mul_of_not_sameCycle)

variable {α : Type*} [Fintype α] [DecidableEq α]

section Setoid

variable {β : Type*} [Fintype β]

omit [Fintype β] in
/-- Merging two classes of an equivalence relation lowers the number of classes by one. -/
private theorem card_quotient_merge [Finite β] (r r' : Setoid β)
    (a b : β) (hab : ¬ r a b)
    (hr' : ∀ u v, r' u v ↔ r u v ∨ (r u a ∧ r v b) ∨ (r u b ∧ r v a)) :
    Nat.card (Quotient r) = Nat.card (Quotient r') + 1 := by
  have := Fintype.ofFinite β
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle : ∀ u v, r u v → r' u v := fun u v h => (hr' u v).2 (Or.inl h)
  -- the class map is surjective, and injective away from the class of `b`
  let f : Quotient r → Quotient r' := Quotient.map id hle
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    exact ⟨⟦u⟧, rfl⟩
  have hfab : f ⟦a⟧ = f ⟦b⟧ := Quotient.sound ((hr' a b).2 (Or.inr (Or.inl ⟨r.refl a, r.refl b⟩)))
  have hinj : ∀ p q : Quotient r, f p = f q → p = q ∨ ({p, q} : Finset _) = {⟦a⟧, ⟦b⟧} := by
    intro p q h
    obtain ⟨u, rfl⟩ := Quotient.exists_rep p
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    have h' : r' u v := Quotient.exact h
    rcases (hr' u v).1 h' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Quotient.sound h1)
    · right
      rw [show (⟦u⟧ : Quotient r) = ⟦a⟧ from Quotient.sound h1,
        show (⟦v⟧ : Quotient r) = ⟦b⟧ from Quotient.sound h2]
    · right
      rw [show (⟦u⟧ : Quotient r) = ⟦b⟧ from Quotient.sound h1,
        show (⟦v⟧ : Quotient r) = ⟦a⟧ from Quotient.sound h2, Finset.pair_comm]
  have hne : (⟦a⟧ : Quotient r) ≠ ⟦b⟧ := fun h => hab (Quotient.exact h)
  -- `Quotient r` minus the class of `b` is in bijection with `Quotient r'`
  have hcard : Fintype.card {p : Quotient r // ¬ p = ⟦b⟧} = Fintype.card (Quotient r') := by
    refine Fintype.card_of_bijective (f := fun p => f p.1) ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
      rcases hinj p q h with h1 | h1
      · exact Subtype.ext h1
      · have hpq : p ∈ ({⟦a⟧, ⟦b⟧} : Finset _) := h1 ▸ by simp
        have hqq : q ∈ ({⟦a⟧, ⟦b⟧} : Finset _) := h1 ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpq hqq
        have hp' : p = ⟦a⟧ := hpq.resolve_right hp
        have hq' : q = ⟦a⟧ := hqq.resolve_right hq
        exact Subtype.ext (hp'.trans hq'.symm)
    · intro q
      obtain ⟨p, rfl⟩ := hf q
      by_cases hp : p = ⟦b⟧
      · exact ⟨⟨⟦a⟧, hne⟩, by rw [hp]; exact hfab⟩
      · exact ⟨⟨p, hp⟩, rfl⟩
  have h1 := Fintype.card_subtype_compl (fun p : Quotient r => p = ⟦b⟧)
  rw [Fintype.card_subtype_eq] at h1
  have : 1 ≤ Fintype.card (Quotient r) := Fintype.card_pos_iff.2 ⟨⟦a⟧⟩
  omega

end Setoid

variable {π : Perm α} {x y : α}

omit [Fintype α] in
/-- `swap x y * π` moves only the points sent by `π` to `x` or `y`. -/
private theorem swap_mul_apply_of_ne {w : α} (hx : π w ≠ x) (hy : π w ≠ y) :
    (swap x y * π) w = π w :=
  swap_apply_of_ne_of_ne hx hy

/-! ### Invariance under conjugation and inversion -/

omit [DecidableEq α] in
/- Conjugate permutations have the same number of orbits. -/
theorem cycleQuotientCount_conj (g π : Perm α) :
    cycleQuotientCount (g * π * g⁻¹) = cycleQuotientCount π := by
  unfold cycleQuotientCount
  refine Nat.card_congr (Quotient.congr g.symm fun u v => ?_)
  change SameCycle (g * π * g⁻¹) u v ↔ SameCycle π (g.symm u) (g.symm v)
  exact sameCycle_conj

omit [DecidableEq α] in
/- `π * g` and `g * π` have the same number of orbits. -/
theorem cycleQuotientCount_mul_comm (g π : Perm α) :
    cycleQuotientCount (π * g) = cycleQuotientCount (g * π) := by
  rw [← cycleQuotientCount_conj g (π * g)]
  congr 1
  group


/-! ### Orbits refined by a partition -/

section Partition

/- **Merging the classes of two points.** For an equivalence relation `r` and points `a`, `b`,
the equivalence relation in which `u` and `v` are related when `r u v`, or one of them is related
to `a` and the other to `b`. -/
def _root_.Setoid.mergePair {β : Type*} (r : Setoid β) (a b : β) : Setoid β where
  r u v := r u v ∨ (r u a ∧ r v b) ∨ (r u b ∧ r v a)
  iseqv := by
    refine ⟨fun u => Or.inl (r.refl u), ?_, ?_⟩
    · rintro u v (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (r.symm h)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · rintro u v w (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact Or.inl (r.trans h h')
      · exact Or.inr (Or.inl ⟨r.trans h h1', h2'⟩)
      · exact Or.inr (Or.inr ⟨r.trans h h1', h2'⟩)
      · exact Or.inr (Or.inl ⟨h1, r.trans (r.symm h') h2⟩)
      · exact Or.inl (r.trans h1 (r.trans (r.symm h1') (r.trans h2 (r.symm h2'))))
      · exact Or.inl (r.trans h1 (r.symm h2'))
      · exact Or.inr (Or.inr ⟨h1, r.trans (r.symm h') h2⟩)
      · exact Or.inl (r.trans h1 (r.symm h2'))
      · exact Or.inl (r.trans h1 (r.trans (r.symm h1') (r.trans h2 (r.symm h2'))))

theorem _root_.Setoid.le_mergePair {β : Type*} (r : Setoid β) (a b : β) {u v : β} (h : r u v) :
    r.mergePair a b u v :=
  Or.inl h

theorem _root_.Setoid.mergePair_rel {β : Type*} (r : Setoid β) (a b : β) :
    r.mergePair a b a b :=
  Or.inr (Or.inl ⟨r.refl a, r.refl b⟩)

/- Merging two related points changes nothing. -/
theorem _root_.Setoid.mergePair_iff_of_rel {β : Type*} (r : Setoid β) {a b : β} (hab : r a b)
    (u v : β) : r.mergePair a b u v ↔ r u v := by
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h
    · exact r.trans h1 (r.trans hab (r.symm h2))
    · exact r.trans h1 (r.trans (r.symm hab) (r.symm h2))
  · exact fun h => Or.inl h

/- **Number of classes of an equivalence relation.** The number of equivalence classes of $r$, as a
natural number (zero when there are infinitely many).

Source: introduced here. -/
noncomputable def _root_.Setoid.numClasses {β : Type*} (r : Setoid β) : ℕ :=
  Nat.card (Quotient r)

/- Merging the classes of two unrelated points lowers the number of classes by one. -/
theorem _root_.Setoid.numClasses_mergePair {β : Type*} [Finite β] (r : Setoid β) {a b : β}
    (hab : ¬ r a b) : (r.mergePair a b).numClasses + 1 = r.numClasses :=
  (card_quotient_merge r (r.mergePair a b) a b hab (fun _ _ => Iff.rfl)).symm

/- **One transposition step.** Let the orbits of `π` refine the classes of `r`, and let
`x ≠ y`. Then the orbits of `swap x y * π` refine the classes of `r.mergePair x y`; if `x` and `y`
are unrelated, the number of orbits and the number of classes both drop by one, and otherwise the
classes are unchanged and the number of orbits changes by one. -/
theorem swap_mul_step {r : Setoid α} (hπr : ∀ u v, SameCycle π u v → r u v)
    (hne : x ≠ y) :
    (∀ u v, SameCycle (swap x y * π) u v → r.mergePair x y u v) ∧
    (¬ r x y → cycleQuotientCount (swap x y * π) + 1 = cycleQuotientCount π ∧
      (r.mergePair x y).numClasses + 1 = r.numClasses) ∧
    (r x y → (cycleQuotientCount (swap x y * π) = cycleQuotientCount π + 1 ∨
      cycleQuotientCount (swap x y * π) + 1 = cycleQuotientCount π)) := by
  refine ⟨?_, fun h => ⟨?_, r.numClasses_mergePair h⟩, fun h => ?_⟩
  · -- each step of `swap x y * π` stays in a class of the merged relation
    have hstep : ∀ w, r.mergePair x y w ((swap x y * π) w) := by
      intro w
      have hw : r w (π w) := hπr _ _ (SameCycle.refl π w).apply_right
      by_cases h1 : π w = x
      · have : (swap x y * π) w = y := by simp [Perm.mul_apply, h1]
        rw [this]
        exact Or.inr (Or.inl ⟨h1 ▸ hw, r.refl y⟩)
      by_cases h2 : π w = y
      · have : (swap x y * π) w = x := by simp [Perm.mul_apply, h2]
        rw [this]
        exact Or.inr (Or.inr ⟨h2 ▸ hw, r.refl x⟩)
      · rw [swap_mul_apply_of_ne h1 h2]
        exact Or.inl hw
    intro u v huv
    obtain ⟨k, rfl⟩ := huv.exists_nat_pow_eq
    clear huv
    induction k with
    | zero => exact (r.mergePair x y).refl u
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (r.mergePair x y).trans ih (hstep _)
  · exact cycleQuotientCount_swap_mul_of_not_sameCycle (fun hs => h (hπr _ _ hs))
  · by_cases hs : SameCycle π x y
    · exact Or.inl (cycleQuotientCount_swap_mul_of_sameCycle hne hs)
    · exact Or.inr (cycleQuotientCount_swap_mul_of_not_sameCycle hs)

/- **Equivalence relation generated by a relation and some pairs.** -/
theorem _root_.Setoid.eqvGen_insert_iff {β : Type*} (base : β → β → Prop) (P : β → β → Prop)
    (a b : β) (u v : β) :
    Relation.EqvGen (fun x y => base x y ∨ P x y ∨ (x = a ∧ y = b)) u v ↔
      (Relation.EqvGen.setoid (fun x y => base x y ∨ P x y)).mergePair a b u v := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with h | h | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl h))
      · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr h))
      · exact Setoid.mergePair_rel _ _ _
    | refl x => exact (Setoid.mergePair _ a b).refl x
    | symm x y _ ih => exact (Setoid.mergePair _ a b).symm ih
    | trans x y z _ _ ih1 ih2 => exact (Setoid.mergePair _ a b).trans ih1 ih2
  · have hmono : ∀ x y, Relation.EqvGen (fun x y => base x y ∨ P x y) x y →
        Relation.EqvGen (fun x y => base x y ∨ P x y ∨ (x = a ∧ y = b)) x y := by
      intro x y h
      refine Relation.EqvGen.mono (fun x y h => ?_) _ _ h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hab : Relation.EqvGen (fun x y => base x y ∨ P x y ∨ (x = a ∧ y = b)) a b :=
      Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hmono _ _ h
    · exact ((hmono _ _ h1).trans _ _ _ hab).trans _ _ _ (hmono _ _ h2).symm
    · exact ((hmono _ _ h1).trans _ _ _ hab.symm).trans _ _ _ (hmono _ _ h2).symm

end Partition

/-! ### Classes inside an invariant set -/

section ClassesOn

variable {β : Type*}

/- **Number of classes inside a set.** For an equivalence relation `r` and a predicate `P`, the
number of classes of `r` that contain an element satisfying `P`. -/
noncomputable def _root_.Setoid.numClassesOn (r : Setoid β) (P : β → Prop) : ℕ :=
  Nat.card {q : Quotient r // ∃ b, P b ∧ ⟦b⟧ = q}

/- A predicate is invariant under an equivalence relation when related elements both satisfy it
or both fail it. -/
def _root_.Setoid.Invariant (r : Setoid β) (P : β → Prop) : Prop := ∀ u v, r u v → (P u ↔ P v)

/- **Splitting the classes along an invariant predicate.** -/
theorem _root_.Setoid.numClasses_eq_add [Finite β] (r : Setoid β) (P : β → Prop)
    (hP : r.Invariant P) : r.numClasses = r.numClassesOn P + r.numClassesOn (fun b => ¬ P b) := by
  classical
  have : Fintype β := Fintype.ofFinite β
  unfold Setoid.numClasses Setoid.numClassesOn
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have : ∀ q : Quotient r, (¬ ∃ b, P b ∧ ⟦b⟧ = q) ↔ ∃ b, ¬ P b ∧ ⟦b⟧ = q := by
    intro q
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    constructor
    · intro h
      exact ⟨b, fun hb => h ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨c, hc, hcb⟩ ⟨d, hd, hdb⟩
      have : r c d := Quotient.exact (hcb.trans hdb.symm)
      exact hc ((hP c d this).2 hd)
  have hcard := Fintype.card_subtype_compl (fun q : Quotient r => ∃ b, P b ∧ ⟦b⟧ = q)
  rw [Fintype.card_congr (Equiv.subtypeEquivRight this)] at hcard
  have hle := Fintype.card_subtype_le (fun q : Quotient r => ∃ b, P b ∧ ⟦b⟧ = q)
  change _ = _ + Fintype.card {q : Quotient r // ∃ b, ¬ P b ∧ ⟦b⟧ = q}
  omega

/- **Transporting classes along a bijection.** -/
theorem _root_.Setoid.numClassesOn_congr {γ : Type*} (r : Setoid β) (r' : Setoid γ) (P : β → Prop)
    (Q : γ → Prop) (g : β ≃ γ) (hr : ∀ u v, r u v ↔ r' (g u) (g v)) (hPQ : ∀ u, P u ↔ Q (g u)) :
    r.numClassesOn P = r'.numClassesOn Q := by
  unfold Setoid.numClassesOn
  refine Nat.card_congr ((Quotient.congr g hr).subtypeEquiv fun q => ?_)
  obtain ⟨b, rfl⟩ := Quotient.exists_rep q
  constructor
  · rintro ⟨c, hc, hcb⟩
    exact ⟨g c, (hPQ c).1 hc, by rw [← hcb]; rfl⟩
  · rintro ⟨c, hc, hcb⟩
    refine ⟨g.symm c, (hPQ _).2 (by simpa using hc), ?_⟩
    have : (Quotient.congr g hr) ⟦g.symm c⟧ = (Quotient.congr g hr) ⟦b⟧ := by
      rw [← hcb]
      change ⟦g (g.symm c)⟧ = _
      simp
    exact (Quotient.congr g hr).injective this

/- Two equivalence relations that agree on the elements satisfying an invariant predicate have
the same number of classes inside it. -/
theorem _root_.Setoid.numClassesOn_eq_of_agree (r r' : Setoid β) (P : β → Prop)
    (h : ∀ u v, P u → (r u v ↔ r' u v)) : r.numClassesOn P = r'.numClassesOn P := by
  unfold Setoid.numClassesOn
  -- both sides are in bijection with the classes of `P`-elements under `r`
  let e : {q : Quotient r // ∃ b, P b ∧ ⟦b⟧ = q} → {q : Quotient r' // ∃ b, P b ∧ ⟦b⟧ = q} :=
    fun q => ⟨Quotient.mk r' q.2.choose, q.2.choose, q.2.choose_spec.1, rfl⟩
  refine Nat.card_congr (Equiv.ofBijective e ⟨?_, ?_⟩)
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    have h1 : r' hp.choose hq.choose := Quotient.exact (congrArg Subtype.val hpq)
    have h2 : r hp.choose hq.choose := (h _ _ hp.choose_spec.1).2 h1
    refine Subtype.ext ?_
    change p = q
    rw [← hp.choose_spec.2, ← hq.choose_spec.2]
    exact Quotient.sound h2
  · rintro ⟨q, b, hb, rfl⟩
    refine ⟨⟨⟦b⟧, b, hb, rfl⟩, Subtype.ext ?_⟩
    have hc := (⟨b, hb, rfl⟩ : ∃ c, P c ∧ (⟦c⟧ : Quotient r) = ⟦b⟧)
    change Quotient.mk r' (Exists.choose hc) = ⟦b⟧
    have h1 : r hc.choose b := Quotient.exact hc.choose_spec.2
    exact Quotient.sound ((h _ _ hc.choose_spec.1).1 h1)

/- One class inside a nonempty set: all its elements are related. -/
theorem _root_.Setoid.numClassesOn_eq_one_iff (r : Setoid β) (P : β → Prop) :
    r.numClassesOn P = 1 ↔ (∃ b, P b) ∧ ∀ u v, P u → P v → r u v := by
  unfold Setoid.numClassesOn
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, ⟨⟨q, b, hb, rfl⟩⟩⟩
    refine ⟨⟨b, hb⟩, fun u v hu hv => ?_⟩
    have := hsub.elim ⟨⟦u⟧, u, hu, rfl⟩ ⟨⟦v⟧, v, hv, rfl⟩
    exact Quotient.exact (congrArg Subtype.val this)
  · rintro ⟨⟨b, hb⟩, hall⟩
    refine ⟨⟨fun ⟨p, u, hu, hup⟩ ⟨q, v, hv, hvq⟩ => Subtype.ext ?_⟩, ⟨⟨⟦b⟧, b, hb, rfl⟩⟩⟩
    change p = q
    rw [← hup, ← hvq]
    exact Quotient.sound (hall u v hu hv)

/- At least one class inside a nonempty set. -/
theorem _root_.Setoid.one_le_numClassesOn [Finite β] (r : Setoid β) (P : β → Prop) {b : β}
    (hb : P b) : 1 ≤ r.numClassesOn P := by
  unfold Setoid.numClassesOn
  have : Finite {q : Quotient r // ∃ b, P b ∧ ⟦b⟧ = q} := inferInstance
  exact Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨⟨⟦b⟧, b, hb, rfl⟩⟩, inferInstance⟩)

end ClassesOn

/-! ### Orbits inside an invariant set -/

omit [DecidableEq α] [Fintype α] in
/- Two permutations agreeing on an invariant set have the same orbit relation on it. -/
theorem sameCycle_iff_of_agree [Finite α] {π π' : Perm α} {P : α → Prop} (hP : ∀ d, P d → P (π d))
    (hagree : ∀ d, P d → π d = π' d) {u v : α} (hu : P u) :
    SameCycle π u v ↔ SameCycle π' u v := by
  have := Fintype.ofFinite α
  have hiter : ∀ k : ℕ, P ((π ^ k) u) ∧ (π ^ k) u = (π' ^ k) u := by
    intro k
    induction k with
    | zero => simp [hu]
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← ih.2]
      exact ⟨hP _ ih.1, hagree _ ih.1⟩
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, (hiter k).2]⟩
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, (hiter k).2]⟩

omit [DecidableEq α] [Fintype α] in
/- An invariant set of a permutation is invariant under its orbit relation. -/
theorem invariant_sameCycle [Finite α] {π : Perm α} {P : α → Prop} (hP : ∀ d, P (π d) ↔ P d) :
    (SameCycle.setoid π).Invariant P := by
  have := Fintype.ofFinite α
  intro u v h
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, hP]; exact ih

/-! ### Counting orbits by their least elements -/

omit [DecidableEq α] in
/- Every point of the orbit of `x` is reached in fewer than `card α` steps. -/
theorem SameCycle.exists_pow_eq_lt_card {π : Perm α} {x y : α} (h : SameCycle π x y) :
    ∃ j < Fintype.card α, (π ^ j) x = y := by
  classical
  by_cases hx : x ∈ π.support
  · obtain ⟨j, hj, hjy⟩ := h.exists_pow_eq_of_mem_support hx
    exact ⟨j, hj.trans_le (Finset.card_le_univ _), hjy⟩
  · have hfix : π x = x := by simpa using hx
    have hy : y = x := by
      obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
    exact ⟨0, Fintype.card_pos_iff.2 ⟨x⟩, by simp [hy]⟩

omit [DecidableEq α] in
/- **Counting orbits by their least elements.** Let `e` identify the finite type `α` with the
natural numbers below `N`, and let `f : ℕ → ℕ` act on these numbers as `π` acts on `α`. Then the
numbers `x < N` with `x ≤ f^[j] x` for every `j < N` are the least elements of the orbits, and
there are as many of them as orbits of `π`. -/
theorem length_filter_orbitMin (π : Perm α) (e : α → ℕ) (he : Function.Injective e)
    (N : ℕ)
    (hN : ∀ x, x < N ↔ ∃ d, e d = x) (f : ℕ → ℕ) (hf : ∀ d, f (e d) = e (π d)) :
    ((List.range N).filter fun x => (List.range N).all fun j => decide (x ≤ f^[j] x)).length =
      cycleQuotientCount π := by
  classical
  classical
  have hiter : ∀ (j : ℕ) (d : α), f^[j] (e d) = e ((π ^ j) d) := by
    intro j
    induction j with
    | zero => intro d; rfl
    | succ j ih =>
      intro d
      rw [Function.iterate_succ_apply', ih, hf, pow_succ', Perm.mul_apply]
  have hcard : Fintype.card α = N := by
    have : Fintype.card α = (Finset.univ.image e).card :=
      (Finset.card_image_of_injective _ he).symm
    rw [this]
    have hset : Finset.univ.image e = Finset.range N := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      exact (hN x).symm
    rw [hset, Finset.card_range]
  -- the least elements of the orbits
  set Min : α → Prop := fun d => ∀ d', SameCycle π d d' → e d ≤ e d'
  have hmin : ∀ d, (∀ j < N, e d ≤ f^[j] (e d)) ↔ Min d := by
    intro d
    constructor
    · intro h d' hd'
      obtain ⟨j, hj, rfl⟩ := hd'.exists_pow_eq_lt_card
      rw [← hiter]
      exact h j (hcard ▸ hj)
    · intro h j _
      rw [hiter]
      exact h _ ⟨j, by rw [zpow_natCast]⟩
  have hlist : ((List.range N).filter fun x => (List.range N).all fun j => decide (x ≤ f^[j] x)) =
      (List.range N).filter fun x => decide (∃ d, e d = x ∧ Min d) := by
    refine List.filter_congr fun x hx => ?_
    rw [List.mem_range] at hx
    obtain ⟨d, rfl⟩ := (hN x).1 hx
    have hall : ((List.range N).all fun j => decide (e d ≤ f^[j] (e d))) = true ↔ Min d := by
      rw [List.all_eq_true]
      simp only [List.mem_range, decide_eq_true_eq]
      exact hmin d
    rw [Bool.eq_iff_iff, hall, decide_eq_true_eq]
    exact ⟨fun h => ⟨d, rfl, h⟩, fun ⟨d', hd', h⟩ => he hd' ▸ h⟩
  rw [hlist, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.toFinset_filter,
    List.toFinset_range]
  -- the filtered numbers are the images of the least elements
  have himage : (Finset.range N).filter (fun x => decide (∃ d, e d = x ∧ Min d) = true) =
      (Finset.univ.filter Min).image e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, d, rfl, hd⟩; exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨(hN _).2 ⟨d, rfl⟩, d, rfl, hd⟩
  rw [himage, Finset.card_image_of_injective _ he]
  -- the least elements are in bijection with the orbits
  unfold cycleQuotientCount
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.ofBijective (fun d => ⟦d.1⟧) ⟨?_, ?_⟩)
  · rintro ⟨d, hd⟩ ⟨d', hd'⟩ h
    have hs : SameCycle π d d' := Quotient.exact h
    exact Subtype.ext (he (le_antisymm (hd d' hs) (hd' d hs.symm)))
  · intro q
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    -- a point of least value in the orbit of `d`
    obtain ⟨d', hd', hmin'⟩ := Finset.exists_min_image
      (Finset.univ.filter fun d' => SameCycle π d d') e
      ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, SameCycle.refl _ _⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd' hmin'
    refine ⟨⟨d', fun d'' hd'' => hmin' d'' (hd'.trans hd'')⟩, ?_⟩
    exact Quotient.sound hd'.symm

/-! ### The size of an orbit -/

omit [DecidableEq α] [Fintype α] in
theorem mem_periodicPts [Finite α] (π : Perm α) (x : α) : x ∈ Function.periodicPts π :=
  Function.mk_mem_periodicPts (orderOf_pos π) (by
    change (π ^ orderOf π) x = x
    rw [pow_orderOf_eq_one, Perm.one_apply])

/- **Orbit size and minimal period.** For a permutation $\pi$ of a finite type and a point $x$,
the orbit of $x$ under $\pi$ has exactly as many points as the minimal period of $x$ under $\pi$.

Source: derived here. -/
theorem card_sameCycle_eq_minimalPeriod (π : Perm α) (x : α) :
    (Finset.univ.filter fun y => SameCycle π x y).card = Function.minimalPeriod π x := by
  classical
  have himg : (Finset.univ.filter fun y => SameCycle π x y) =
      (Finset.range (Function.minimalPeriod π x)).image fun j => (π ^ j) x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      refine ⟨k % Function.minimalPeriod π x, Nat.mod_lt _
        (Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts π x)), ?_⟩
      change π^[k % Function.minimalPeriod π x] x = π^[k] x
      exact Function.iterate_mod_minimalPeriod_eq
    · rintro ⟨j, -, rfl⟩
      exact ⟨j, by rw [zpow_natCast]⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  exact Function.iterate_injOn_Iio_minimalPeriod (f := π) (x := x) (Finset.mem_range.1 ha)
    (Finset.mem_range.1 hb) h

end Equiv.Perm
