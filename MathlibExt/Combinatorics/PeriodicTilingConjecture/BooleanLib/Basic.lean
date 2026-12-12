/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Expressible
public import Mathlib.Data.ZMod.Basic

/-!
# Boolean functions: basic tools

Helpers for Section 6 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling
conjecture*, Ann. of Math. 200 (2024): the parity map `ℤ/2^Mℤ → ℤ/2ℤ`, arithmetic of odd
elements of `ℤ/2^Mℤ`, finite conjunctions and constant properties in the language of weakly
expressible properties, and the expressibility of a single boolean function (Proposition 6.2).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

namespace BooleanLib

variable {M : ℕ}

/-! ### Parity and odd elements of `ℤ/2^Mℤ` -/

/-- Reduction modulo `2` of `ℤ/2^Mℤ`, for `M ≥ 1`. -/
def par (hM : 1 ≤ M) : ZMod (2 ^ M) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)

/-- An element of `ℤ/2^Mℤ` has parity `1` exactly when its representative is odd. -/
theorem par_eq_one_iff (hM : 1 ≤ M) (z : ZMod (2 ^ M)) : par hM z = 1 ↔ Odd z.val := by
  rw [par, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_one_iff_odd]

/-- Every element of `ℤ/2ℤ` is `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u; decide

/-- In `ℤ/2ℤ`, an element different from `u` equals any other element different from `u`. -/
theorem zmod_two_eq_of_ne {u v w : ZMod 2} (h : u ≠ v) (hw : w ≠ u) : w = v := by
  revert u v w; decide

/-- Two different elements of `ℤ/2ℤ` differ by `1`. -/
theorem zmod_two_sub_eq_one_of_ne {u v : ZMod 2} (h : u ≠ v) : v - u = 1 := by
  revert u v; decide

/-- The parity of `a + b [t]` for odd `b`. -/
theorem par_add_mul_ind (hM : 1 ≤ M) {a b : ZMod (2 ^ M)} (hb : Odd b.val) (t : Bool) :
    par hM (a + b * (if t then 1 else 0)) = par hM a + (if t then 1 else 0) := by
  have : par hM b = 1 := (par_eq_one_iff hM b).2 hb
  cases t <;> simp [this]

/-- An odd element of `ℤ/2^Mℤ` is a unit. -/
theorem isUnit_of_odd {b : ZMod (2 ^ M)} (hb : Odd b.val) : IsUnit b := by
  have h := (ZMod.isUnit_iff_coprime b.val (2 ^ M)).2 ((Nat.coprime_two_right.2 hb).pow_right M)
  rwa [ZMod.natCast_zmod_val] at h

/-- `2 ≠ 0` in `ℤ/2^Mℤ` for `M ≥ 2`. -/
theorem two_ne_zero' (hM : 2 ≤ M) : (2 : ZMod (2 ^ M)) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod (2 ^ M)) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have h4 : 2 ^ 2 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
  have := Nat.le_of_dvd (by norm_num) h'
  omega

/-- Twice an odd element of `ℤ/2^Mℤ` is non-zero for `M ≥ 2`. -/
theorem two_mul_ne_zero_of_odd (hM : 2 ≤ M) {b : ZMod (2 ^ M)} (hb : Odd b.val) :
    2 * b ≠ 0 := by
  intro h
  exact two_ne_zero' hM ((isUnit_of_odd hb).mul_left_eq_zero.1 h)

/-- Cancellation of an odd factor in `ℤ/2^Mℤ`. -/
theorem mul_left_cancel_of_odd {b u v : ZMod (2 ^ M)} (hb : Odd b.val) (h : b * u = b * v) :
    u = v :=
  (isUnit_of_odd hb).mul_left_cancel h

/-- `[t] ∈ {0, 1}` determines `t`, after an odd factor. -/
theorem ind_inj_of_odd {b : ZMod (2 ^ M)} (hM : 1 ≤ M) (hb : Odd b.val) {s t : Bool}
    (h : b * (if s then 1 else 0) = b * (if t then 1 else 0)) : s = t := by
  have h' := mul_left_cancel_of_odd hb h
  have h10 : (1 : ZMod (2 ^ M)) ≠ 0 := by
    intro h1
    have := congrArg (par hM) h1
    simp at this
  cases s <;> cases t <;> simp_all

/-! ### Unique existence over `Fin 2` and `Fin 4` -/

/-- Unique existence over `Fin 2`, spelled out. -/
theorem existsUnique_fin_two {P : Fin 2 → Prop} :
    (∃! j, P j) ↔ (P 0 ∧ ¬P 1) ∨ (¬P 0 ∧ P 1) := by
  constructor
  · rintro ⟨j, hj, hu⟩
    have h : ∀ k, P k → k = j := hu
    fin_cases j <;> simp only [Fin.isValue] at hj ⊢ <;> [left; right] <;>
      refine ⟨?_, ?_⟩ <;> first | exact hj | (intro hk; have := h _ hk; revert this; decide)
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    all_goals first
      | exact ⟨0, h0, fun k hk => by fin_cases k <;> simp_all⟩
      | exact ⟨1, h1, fun k hk => by fin_cases k <;> simp_all⟩

/-- Unique existence over `Fin 4`, spelled out. -/
theorem existsUnique_fin_four {P : Fin 4 → Prop} : (∃! j, P j) ↔
    (P 0 ∧ ¬P 1 ∧ ¬P 2 ∧ ¬P 3) ∨ (¬P 0 ∧ P 1 ∧ ¬P 2 ∧ ¬P 3) ∨
      (¬P 0 ∧ ¬P 1 ∧ P 2 ∧ ¬P 3) ∨ (¬P 0 ∧ ¬P 1 ∧ ¬P 2 ∧ P 3) := by
  constructor
  · rintro ⟨j, hj, hu⟩
    have h : ∀ k, P k → k = j := hu
    fin_cases j <;> simp only [Fin.isValue] at hj ⊢ <;>
      [left; (right; left); (right; right; left); (right; right; right)] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | exact hj | (intro hk; have := h _ hk; revert this; decide)
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    all_goals first
      | exact ⟨0, h0, fun k hk => by fin_cases k <;> simp_all⟩
      | exact ⟨1, h1, fun k hk => by fin_cases k <;> simp_all⟩
      | exact ⟨2, h2, fun k hk => by fin_cases k <;> simp_all⟩
      | exact ⟨3, h3, fun k hk => by fin_cases k <;> simp_all⟩

/-! ### Finite conjunctions and constant properties -/

section Closure

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A finite conjunction of weakly expressible properties is weakly expressible
(Lemma 4.22(iii)). -/
theorem weaklyExpressible_forall {ι : Type*} [Finite ι] {P : ι → (G → H) → Prop}
    (h : ∀ i, WeaklyExpressible (P i)) : WeaklyExpressible (fun α => ∀ i, P i α) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, WeaklyExpressible (fun α => ∀ i ∈ s, P i α) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact expressible_true.weaklyExpressible.congr (by simp)
    | insert j s _ ih =>
      exact ((h j).and ih).congr (by intro α; simp)
  exact (key Finset.univ).congr (by simp)

/-- The functional equation with no terms, which has no solutions. -/
def emptyFunEq : FunEq G H := ⟨0, Fin.elim0, Fin.elim0⟩

/-- The functional equation with no terms has no solutions. -/
theorem emptyFunEq_holds (α : G → H) : ¬ (emptyFunEq : FunEq G H).Holds α := by
  intro h
  obtain ⟨j, -⟩ := h 0 0
  exact j.elim0

/-- A constant property is weakly expressible. -/
theorem weaklyExpressible_const (c : Prop) : WeaklyExpressible (fun _ : G → H => c) := by
  by_cases hc : c
  · exact expressible_true.weaklyExpressible.congr (by simp [hc])
  · exact (emptyFunEq (G := G) (H := H)).expressible.weaklyExpressible.congr
      (fun α => by simp [hc, emptyFunEq_holds α])

/-- A property guarded by a constant hypothesis is weakly expressible. -/
theorem weaklyExpressible_imp {P : (G → H) → Prop} (c : Prop) (hP : WeaklyExpressible P) :
    WeaklyExpressible (fun α => c → P α) := by
  by_cases hc : c
  · exact hP.congr (by simp [hc])
  · exact (weaklyExpressible_const (G := G) (H := H) True).congr (by simp [hc])

end Closure

/-! ### A single boolean function (Proposition 6.2) -/

section SingleBoolean

variable {G : Type*} [AddCommGroup G]

/-- `f` is `(e, {a, a + b})`-boolean with `b` odd: `f x = a + b [β x]` with `β` flipping along
`e` (Definition 6.1, normalized). -/
def IsBool (e : G) (f : G → ZMod (2 ^ M)) : Prop :=
  ∃ a b : ZMod (2 ^ M), Odd b.val ∧ ∃ β : G → Bool,
    (∀ x, f x = a + b * (if β x then 1 else 0)) ∧ ∀ x, β (x + e) = !β x

/-- The even elements of `ℤ/2^Mℤ`. -/
def evenSet (hM : 1 ≤ M) : Set (ZMod (2 ^ M)) := {z | par hM z = 0}

/-- Equation (6.2): `(α x + 2ℤ/2^Mℤ) ⊎ (α (x + e) + 2ℤ/2^Mℤ) = ℤ/2^Mℤ`. -/
def eqParity (hM : 1 ≤ M) (e : G) : FunEq G (ZMod (2 ^ M)) :=
  ⟨2, ![0, e], ![evenSet hM, evenSet hM]⟩

/-- Equation (6.3) for a generator `g`:
`{α (x + g)} ⊎ {α (x + e + g)} ⊎ (α x + 2ℤ/2^Mℤ \ {0}) ⊎ (α (x + e) + 2ℤ/2^Mℤ \ {0}) = ℤ/2^Mℤ`.
-/
def eqPair (hM : 1 ≤ M) (e g : G) : FunEq G (ZMod (2 ^ M)) :=
  ⟨4, ![g, e + g, 0, e], ![{0}, {0}, evenSet hM \ {0}, evenSet hM \ {0}]⟩

/-- `y - v` is a non-zero even element exactly when `y ≠ v` have the same parity. -/
theorem mem_evenSet_diff (hM : 1 ≤ M) (y v : ZMod (2 ^ M)) :
    y - v ∈ evenSet hM \ {0} ↔ par hM y = par hM v ∧ y ≠ v := by
  simp [evenSet, sub_eq_zero]

/-- Equation (6.2) says that `f x` and `f (x + e)` have different parities. -/
theorem eqParity_holds (hM : 1 ≤ M) (e : G) (f : G → ZMod (2 ^ M)) :
    (eqParity hM e).Holds f ↔ ∀ x, par hM (f x) ≠ par hM (f (x + e)) := by
  have hsurj : ∀ w : ZMod 2, ∃ y : ZMod (2 ^ M), par hM y = w := by
    intro w
    rcases zmod_two_eq_zero_or_one w with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  simp only [FunEq.Holds, eqParity, existsUnique_fin_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, add_zero, Matrix.cons_val_one, evenSet,
    Set.mem_ofPred_eq, map_sub, sub_eq_zero]
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := hsurj (par hM (f x))
    rcases h x y with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact h1 (hy.trans hx)
    · exact h0 hy
  · intro h x y
    by_cases hy : par hM y = par hM (f x)
    · exact Or.inl ⟨hy, fun h' => h x (hy.symm.trans h')⟩
    · exact Or.inr ⟨hy, zmod_two_eq_of_ne (h x) hy⟩

/-- The tiling condition of (6.3) at a point, in terms of the four values involved. -/
theorem pair_tile_iff (hM : 1 ≤ M) {u w u' w' : ZMod (2 ^ M)} (h : par hM u ≠ par hM w) :
    (∀ y, (y = u' ∧ ¬y = w' ∧ ¬(par hM y = par hM u ∧ y ≠ u) ∧
          ¬(par hM y = par hM w ∧ y ≠ w)) ∨
        (¬y = u' ∧ y = w' ∧ ¬(par hM y = par hM u ∧ y ≠ u) ∧
          ¬(par hM y = par hM w ∧ y ≠ w)) ∨
        (¬y = u' ∧ ¬y = w' ∧ (par hM y = par hM u ∧ y ≠ u) ∧
          ¬(par hM y = par hM w ∧ y ≠ w)) ∨
        (¬y = u' ∧ ¬y = w' ∧ ¬(par hM y = par hM u ∧ y ≠ u) ∧
          (par hM y = par hM w ∧ y ≠ w))) ↔
      (u' = u ∧ w' = w ∨ u' = w ∧ w' = u) := by
  have huw : u ≠ w := fun h' => h (congrArg _ h')
  have hwu : par hM w ≠ par hM u := fun h' => h h'.symm
  have hwu' : w ≠ u := fun h' => huw h'.symm
  constructor
  · intro H
    have hu := H u
    have hw := H w
    by_cases h1 : u' = u
    · left
      refine ⟨h1, ?_⟩
      rcases hw with ⟨h0, -⟩ | ⟨-, h1', -⟩ | ⟨-, -, ⟨h2, -⟩, -⟩ | ⟨-, -, -, ⟨-, h3⟩⟩
      · exact absurd (h0.trans h1) hwu'
      · exact h1'.symm
      · exact absurd h2 hwu
      · exact absurd rfl h3
    · right
      rcases hu with ⟨h0, -⟩ | ⟨-, h1', -⟩ | ⟨-, -, ⟨-, h2⟩, -⟩ | ⟨-, -, -, ⟨h3, -⟩⟩
      · exact absurd h0.symm h1
      · refine ⟨?_, h1'.symm⟩
        rcases hw with ⟨h0, -⟩ | ⟨-, h1'', -⟩ | ⟨-, -, ⟨h2, -⟩, -⟩ | ⟨-, -, -, ⟨-, h3⟩⟩
        · exact h0.symm
        · exact absurd (h1'.trans h1''.symm) huw
        · exact absurd h2 hwu
        · exact absurd rfl h3
      · exact absurd rfl h2
      · exact absurd h3 h
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) y <;> rw [h1, h2]
    · by_cases hyu : y = u
      · subst hyu
        exact Or.inl ⟨rfl, huw, fun h' => h'.2 rfl, fun h' => h h'.1⟩
      by_cases hyw : y = w
      · subst hyw
        exact Or.inr (Or.inl ⟨hyu, rfl, fun h' => h h'.1.symm, fun h' => h'.2 rfl⟩)
      by_cases hp : par hM y = par hM u
      · exact Or.inr (Or.inr (Or.inl ⟨hyu, hyw, ⟨hp, hyu⟩, fun h' => h (hp.symm.trans h'.1)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hyu, hyw, fun h' => hp h'.1,
          ⟨zmod_two_eq_of_ne h hp, hyw⟩⟩))
    · by_cases hyu : y = u
      · subst hyu
        exact Or.inr (Or.inl ⟨huw, rfl, fun h' => h'.2 rfl, fun h' => h h'.1⟩)
      by_cases hyw : y = w
      · subst hyw
        exact Or.inl ⟨rfl, hyu, fun h' => h h'.1.symm, fun h' => h'.2 rfl⟩
      by_cases hp : par hM y = par hM u
      · exact Or.inr (Or.inr (Or.inl ⟨hyw, hyu, ⟨hp, hyu⟩, fun h' => h (hp.symm.trans h'.1)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hyw, hyu, fun h' => hp h'.1,
          ⟨zmod_two_eq_of_ne h hp, hyw⟩⟩))

/-- Given (6.2), equation (6.3) for `g` says that the pair `{f x, f (x + e)}` is invariant
under translation by `g`. -/
theorem eqPair_holds_iff (hM : 1 ≤ M) (e g : G) (f : G → ZMod (2 ^ M))
    (hpar : ∀ x, par hM (f x) ≠ par hM (f (x + e))) :
    (eqPair hM e g).Holds f ↔ ∀ x, ({f (x + g), f (x + g + e)} : Set (ZMod (2 ^ M))) =
      {f x, f (x + e)} := by
  simp only [Set.pair_eq_pair_iff]
  refine forall_congr' fun x => ?_
  rw [← pair_tile_iff hM (u' := f (x + g)) (w' := f (x + g + e)) (hpar x)]
  have hs : x + (e + g) = x + g + e := by abel
  simp only [eqPair, existsUnique_fin_four, Fin.isValue, Matrix.cons_val, Matrix.cons_val_one,
    Matrix.cons_val_zero, Set.mem_singleton_iff, sub_eq_zero, mem_evenSet_diff, add_zero, hs]

/-- **Expressing a single boolean function** (Proposition 6.2): for finitely generated `G`,
being `(e, {a, a + b})`-boolean with `b` odd is an expressible property of functions
`G → ℤ/2^Mℤ`. -/
theorem expressible_isBool [AddGroup.FG G] (hM : 1 ≤ M) (e : G) :
    Expressible (IsBool (M := M) e) := by
  classical
  obtain ⟨S, hS⟩ := AddGroup.isAddFG_iff.1 ‹AddGroup.FG G›
  refine ⟨eqParity hM e :: S.toList.map (eqPair hM e), fun f => ?_⟩
  simp only [List.forall_mem_cons, List.forall_mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨a, b, hb, β, hf, hβ⟩
    have hpar : ∀ x, par hM (f x) ≠ par hM (f (x + e)) := by
      intro x
      rw [hf, hf, hβ, par_add_mul_ind hM hb, par_add_mul_ind hM hb]
      cases β x <;> simp
    refine ⟨(eqParity_holds hM e f).2 hpar, fun g _ => (eqPair_holds_iff hM e g f hpar).2 ?_⟩
    intro x
    have hpair : ∀ z, ({f z, f (z + e)} : Set (ZMod (2 ^ M))) = {a, a + b} := by
      intro z
      rw [hf, hf, hβ]
      cases β z <;> simp [Set.pair_comm]
    rw [hpair, hpair]
  · rintro ⟨h62, h63⟩
    have hpar := (eqParity_holds hM e f).1 h62
    set P : G → Set (ZMod (2 ^ M)) := fun x => {f x, f (x + e)} with hP
    have hgen : ∀ g ∈ S, ∀ x, P (x + g) = P x := fun g hg =>
      (eqPair_holds_iff hM e g f hpar).1 (h63 g hg)
    let Hs : AddSubgroup G :=
      { carrier := {g | ∀ x, P (x + g) = P x}
        zero_mem' := by simp
        add_mem' := fun {g h} hg hh x => by
          simp only [Set.mem_ofPred_eq] at hg hh ⊢
          rw [← add_assoc, hh, hg]
        neg_mem' := fun {g} hg x => by
          simp only [Set.mem_ofPred_eq] at hg ⊢
          rw [← hg (x + -g)]
          simp }
    have hle : AddSubgroup.closure (S : Set G) ≤ Hs :=
      (AddSubgroup.closure_le Hs).2 fun g hg => hgen g hg
    rw [hS] at hle
    have hall : ∀ x, P x = {f 0, f e} := by
      intro x
      have := (hle (AddSubgroup.mem_top x)) 0
      simpa [hP] using this
    have hne : f 0 ≠ f e := by
      intro h'
      apply hpar 0
      simp [h']
    refine ⟨f 0, f e - f 0, ?_, fun x => decide (f x = f e), ?_, ?_⟩
    · rw [← par_eq_one_iff hM, map_sub]
      refine zmod_two_sub_eq_one_of_ne ?_
      simpa using hpar 0
    · intro x
      have hmem : f x ∈ P x := Set.mem_insert _ _
      rw [hall x, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      by_cases hx : f x = f e
      · simp [hx]
      · rcases hmem with h' | h'
        · simp only [hx, decide_false, Bool.false_eq_true, ite_false, mul_zero, add_zero]
          exact h'
        · exact absurd h' hx
    · intro x
      have hmem : f x ∈ P x := Set.mem_insert _ _
      have hmem' : f (x + e) ∈ P x := Set.mem_insert_of_mem _ rfl
      have hdiff : f x ≠ f (x + e) := fun h' => hpar x (congrArg _ h')
      rw [hall x, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem hmem'
      rcases hmem with h1 | h1 <;> rcases hmem' with h2 | h2
      · exact absurd (h1.trans h2.symm) hdiff
      · simp [h1, h2, hne]
      · simp [h1, h2, hne]
      · exact absurd (h1.trans h2.symm) hdiff

end SingleBoolean

end BooleanLib

end MathlibExt.Combinatorics.PeriodicTiling
