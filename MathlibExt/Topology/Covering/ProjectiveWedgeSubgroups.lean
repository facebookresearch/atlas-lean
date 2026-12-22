/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubgroupConjugates
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Tactic

/-! # Subgroups for covers of the wedge of projective planes -/

public section

noncomputable section
open Function Set DihedralGroup
namespace ProjectiveWedge
local notation "D" => DihedralGroup 0

-- The notation m=0 means the translation subgroup is trivial, not the whole group.
inductive Kind
  | cycle (m : ℕ)
  | chain (m : ℕ) (j : ZMod m)

private def red (m : ℕ) : ZMod 0 →+* ZMod m :=
  Int.castRingHom _

def turns (m : ℕ) : Subgroup D where
  carrier :=
    {g : D |
      match g with
      | r i => red m i = 0
      | sr _ => False}
  one_mem' := (red m).map_zero
  inv_mem' := by
    rintro (i | i) h
    · exact ((red m).map_neg i).trans ((congrArg Neg.neg h).trans neg_zero)
    · exact h
  mul_mem' := by
    rintro (i | i) (j | j) hi hj
    · exact ((red m).map_add i j).trans ((congrArg₂ (· + ·) hi hj).trans (zero_add _))
    · exact hj
    · exact hi
    · exact False.elim hi

def mirrored (m : ℕ) (a : ZMod m) : Subgroup D where
  carrier :=
    {g : D |
      match g with
      | r i => red m i = 0
      | sr i => red m i = a}
  one_mem' := (red m).map_zero
  inv_mem' := by
    rintro (i | i) h
    · exact ((red m).map_neg i).trans ((congrArg Neg.neg h).trans neg_zero)
    · exact h
  mul_mem' := by
    rintro (i | i) (j | j) hi hj
    · exact ((red m).map_add i j).trans ((congrArg₂ (· + ·) hi hj).trans (zero_add _))
    · exact ((red m).map_sub j i).trans ((congrArg₂ (· - ·) hj hi).trans (sub_zero _))
    · exact ((red m).map_add i j).trans ((congrArg₂ (· + ·) hi hj).trans (add_zero _))
    · exact ((red m).map_sub j i).trans ((congrArg₂ (· - ·) hj hi).trans (sub_self _))

lemma rotation_mem_turns (m : ℕ) (k : ℤ) : r k ∈ turns m ↔ (m : ℤ) ∣ k :=
  ZMod.intCast_zmod_eq_zero_iff_dvd k m

lemma reflection_not_turns (m : ℕ) (k : ℤ) : sr k ∉ turns m :=
  id

lemma rotation_mem_mirrored (m : ℕ) (a : ZMod m) (k : ℤ) :
    r k ∈ mirrored m a ↔ (m : ℤ) ∣ k :=
  ZMod.intCast_zmod_eq_zero_iff_dvd k m

lemma reflection_mem_mirrored (m : ℕ) (a k : ℤ) :
    sr k ∈ mirrored m a ↔ (m : ℤ) ∣ a - k :=
  ZMod.intCast_eq_intCast_iff_dvd_sub k a m

def subgroup : Kind → Subgroup D
  | .cycle m => turns m
  | .chain m j => mirrored m j

def period : Kind → ℕ
  | .cycle m | .chain m _ => m

private def shifts (H : Subgroup D) : AddSubgroup ℤ where
  carrier := {i : ℤ | r (n := 0) i ∈ H}
  zero_mem' := H.one_mem
  add_mem' := fun hi hj ↦ H.mul_mem hi hj
  neg_mem' := fun hi ↦ H.inv_mem hi

private lemma rotations (H : Subgroup D) (i : ℤ) :
    r i ∈ H ↔ (i : ZMod (shifts H).index) = 0 := by
  let K := shifts H; change i ∈ K ↔ _
  obtain ⟨v, hv⟩ := K.isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
  change _ ↔ (i : ZMod K.index) = 0
  rw [← hv, Int.index_zmultiples, Int.mem_zmultiples_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

private lemma recover (c : Kind) : (shifts (subgroup c)).index = period c := by
  have h (i : ℤ) : r i ∈ subgroup c ↔ (i : ZMod (period c)) = 0 := by cases c <;> rfl
  have eq (i : ℤ) := (rotations (subgroup c) i).symm.trans (h i)
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at eq
  apply Nat.dvd_antisymm
  · exact_mod_cast (eq (period c)).mpr (dvd_refl _)
  · exact_mod_cast (eq (shifts (subgroup c)).index).mp (dvd_refl _)

/-- **Subgroups of the infinite dihedral group have unique translation and reflection data.**

Each subgroup consists either of the translations by multiples of $m$, or of these
translations together with all reflections $sr^j$ in one residue class modulo $m$. Here $m$ is
a nonnegative integer; for $m=0$ the only translation is the identity and the reflection
offset, if present, is an integer.

Source: Derived here for the classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 14, printed p. 80. -/
theorem subgroup_bijective : Bijective subgroup := by
  constructor
  · intro c d e
    have per : period c = period d :=
      (recover c).symm.trans ((congrArg (fun H ↦ (shifts H).index) e).trans (recover d))
    cases c with
    | cycle n =>
      cases d with
      | cycle m => exact congrArg Kind.cycle per
      | chain m j =>
        obtain ⟨u, hu⟩ := ZMod.intCast_surjective j
        exact
          False.elim
            (show sr u ∈ turns n by rw [show turns n = mirrored m j from e]; exact hu)
    | chain n i =>
      cases d with
      | cycle m =>
        obtain ⟨u, hu⟩ := ZMod.intCast_surjective i
        exact
          False.elim
            (show sr u ∈ turns m by rw [← show mirrored n i = turns m from e]; exact hu)
      | chain m j =>
        change n = m at per; subst m; congr 1
        obtain ⟨u, hu⟩ := ZMod.intCast_surjective i
        exact
          hu.symm.trans
            (show (u : ZMod n) = j from
              (show sr u ∈ mirrored n j by
                change sr u ∈ subgroup (.chain n j); rw [← e]
                exact hu))
  · intro H; let n := (shifts H).index; by_cases h : ∃ i : ℤ, sr i ∈ H
    · obtain ⟨i, hi⟩ := h; refine ⟨.chain n i, ?_⟩; ext g
      cases g with
      | r k => exact (rotations H k).symm
      | sr k =>
        change ℤ at k; change red n k = (i : ZMod n) ↔ sr k ∈ H
        have eq : sr k ∈ H ↔ r (n := 0) (k - i : ℤ) ∈ H :=
          ⟨fun hk ↦ H.mul_mem hi hk, fun hk ↦ by
            have v := H.mul_mem hi hk
            change sr (i + (k - i) : ℤ) ∈ H at v; simpa [add_sub_cancel] using v⟩
        rw [eq, rotations]
        change (k : ZMod n) = (i : ZMod n) ↔ ((k - i : ℤ) : ZMod n) = 0
        rw [Int.cast_sub, sub_eq_zero]
    · refine ⟨.cycle n, ?_⟩; ext g
      cases g with
      | r k => exact (rotations H k).symm
      | sr k => exact iff_of_false id (fun hk ↦ h ⟨k, hk⟩)

private def clockKey (m : ℕ) : D → ZMod m ⊕ ZMod m
  | r i => .inl (red m i)
  | sr i => .inr (red m i)

private def chainKey (m : ℕ) (a : ZMod m) : D → ZMod m
  | r i => red m i
  | sr i => a - red m i

private def cosetsCycle (m : ℕ) : (D ⧸ turns m) ≃ ZMod m ⊕ ZMod m := by
  have cmp (x y : D) :
    QuotientGroup.leftRel (turns m) x y ↔ clockKey m x = clockKey m y := by
    rw [QuotientGroup.leftRel_apply]
    cases x with
    | r i =>
      cases y with
      | r j =>
        change red m (-i + j) = 0 ↔ Sum.inl (red m i) = Sum.inl (β := ZMod m) (red m j)
        rw [Sum.inl.injEq, map_add, map_neg, neg_add_eq_zero]
      | sr j => exact ⟨False.elim, fun e ↦ nomatch e⟩
    | sr i =>
      cases y with
      | r j => exact ⟨False.elim, fun e ↦ nomatch e⟩
      | sr j =>
        change red m (j - i) = 0 ↔ Sum.inr (α := ZMod m) (red m i) = Sum.inr (red m j)
        rw [Sum.inr.injEq, map_sub, sub_eq_zero, eq_comm]
  apply (Quotient.congrRight (r' := Setoid.ker (clockKey m)) cmp).trans
  apply Setoid.quotientKerEquivOfSurjective
  rintro (a | a) <;> obtain ⟨i, hi⟩ := ZMod.intCast_surjective a
  · exact ⟨r i, congrArg Sum.inl hi⟩
  · exact ⟨sr i, congrArg Sum.inr hi⟩

private def cosetsChain (m : ℕ) (a : ZMod m) : (D ⧸ mirrored m a) ≃ ZMod m := by
  have cmp (x y : D) :
    QuotientGroup.leftRel (mirrored m a) x y ↔ chainKey m a x = chainKey m a y := by
    rw [QuotientGroup.leftRel_apply]
    cases x with
    | r i =>
      cases y with
      | r j =>
        change red m (-i + j) = 0 ↔ red m i = red m j
        rw [map_add, map_neg, neg_add_eq_zero]
      | sr j =>
        change red m (j - -i) = a ↔ red m i = a - red m j; rw [map_sub, map_neg]
        abel_nf; constructor <;> intro h <;> linear_combination (norm := abel) h
    | sr i =>
      cases y with
      | r j =>
        change red m (i + j) = a ↔ a - red m i = red m j; rw [map_add]
        constructor <;> intro h <;> linear_combination (norm := abel) -h
      | sr j =>
        change red m (j - i) = 0 ↔ a - red m i = a - red m j
        rw [map_sub, sub_eq_zero, sub_right_inj, eq_comm]
  exact
    (Quotient.congrRight (r' := Setoid.ker (chainKey m a)) cmp).trans
      (Setoid.quotientKerEquivOfSurjective _
        (fun x ↦ by obtain ⟨i, e⟩ := ZMod.intCast_surjective x; exact ⟨r i, e⟩))

theorem index_cycle (m : ℕ) : (turns m).index = 2 * m := by
  rw [Subgroup.index_eq_card, Nat.card_congr (cosetsCycle m)]
  cases m with
  | zero => exact Nat.card_eq_zero_of_infinite
  | succ n => rw [Nat.card_sum, Nat.card_zmod]; omega

theorem index_chain (m : ℕ) (a : ZMod m) : (mirrored m a).index = m :=
  (Nat.card_congr (cosetsChain m a)).trans (Nat.card_zmod m)

/-! ## Choosing one model in each conjugacy class -/
private def moved (m : ℕ) (g : D) (i : ZMod m) : ZMod m :=
  match g with
  | r k => i - 2 * red m k
  | sr k => 2 * red m k - i

private def moveKind (g : D) : Kind → Kind
  | .cycle m => .cycle m
  | .chain m i => .chain m (moved m g i)

private lemma conjugate (g : D) (c : Kind) :
    (subgroup c).map (MulAut.conj g) = subgroup (moveKind g c) := by
  ext x
  rw [show x ∈ (subgroup c).map (MulAut.conj g) ↔ (MulAut.conj g).symm x ∈ subgroup c
      from Subgroup.mem_map_equiv]
  change g⁻¹ * x * g ∈ subgroup c ↔ x ∈ subgroup (moveKind g c)
  cases c with
  | cycle m =>
    rcases g with k | k <;> rcases x with j | j
    · change red m (-k + j + k) = 0 ↔ red m j = 0; abel_nf
    · rfl
    · change red m (k - (k + j)) = 0 ↔ red m j = 0
      rw [show k - (k + j) = -j by abel, map_neg, neg_eq_zero]
    · rfl
  | chain m i =>
    rcases g with k | k <;> rcases x with j | j
    · change red m (-k + j + k) = 0 ↔ red m j = 0; abel_nf
    · change red m (j - -k + k) = i ↔ red m j = i - 2 * red m k
      rw [map_add, map_sub, map_neg, two_mul]
      constructor <;> intro h <;> linear_combination (norm := abel) h
    · change red m (k - (k + j)) = 0 ↔ red m j = 0
      rw [show k - (k + j) = -j by abel, map_neg, neg_eq_zero]
    · change red m (k - (j - k)) = i ↔ red m j = 2 * red m k - i
      rw [map_sub, map_sub, two_mul]
      constructor <;> intro h <;> linear_combination (norm := abel) -h

private lemma kind_conj (c d : Kind) :
    subgroup d ∈ (subgroup c).conjugateSubgroups ↔ ∃ g : D, moveKind g c = d := by
  change (∃ g : D, (subgroup c).map (MulAut.conj g) = subgroup d) ↔ _
  simp only [conjugate, subgroup_bijective.injective.eq_iff]

-- Degree zero is the infinite-sheet convention. In even degree the two kinds of ends are
-- distinct because conjugation changes a reflection exponent by an even integer.
inductive Shape (n : ℕ)
  | first
  | second (even : 2 ∣ n)
  | cycle (even : 2 ∣ n)

def code {n : ℕ} : Shape n → Kind
  | .first => .chain n 0
  | .second _ => .chain n 1
  | .cycle _ => .cycle (n / 2)

lemma degree {n : ℕ} (c : Shape n) : (subgroup (code c)).index = n := by
  cases c with
  | first => exact index_chain ..
  | second h => exact index_chain ..
  | cycle h => change (turns _).index = _; rw [index_cycle]; omega

private lemma reflect_rep (m : ℕ) (i : ZMod m) :
    ∃ c : Shape m, ∃ k : ℤ, moveKind (r k) (.chain m i) = code c := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
  have norm (v : ℤ) (hv : (v : ZMod m) = (z : ZMod m)) (j : ℤ) (hj : v % 2 = j) :
    ∃ k : ℤ, moved m (r k) (z : ZMod m) = (j : ZMod m) := by
    refine ⟨v / 2, ?_⟩
    change (z : ZMod m) - 2 * ((v / 2 : ℤ) : ZMod m) = (j : ZMod m); rw [← hv]
    exact
      (by push_cast; rfl :
            (v : ZMod m) - 2 * ((v / 2 : ℤ) : ZMod m) =
              ((v - 2 * (v / 2) : ℤ) : ZMod m)).trans
        (congrArg (fun x : ℤ ↦ (x : ZMod m)) (show v - 2 * (v / 2) = j by omega))
  by_cases ev : z % 2 = 0
  · obtain ⟨k, h⟩ := norm z rfl 0 ev
    exact ⟨.first, k, congrArg (Kind.chain m) (by simpa using h)⟩
  by_cases hm : 2 ∣ m
  · obtain ⟨k, h⟩ := norm z rfl 1 (by omega)
    exact ⟨.second hm, k, congrArg (Kind.chain m) (by simpa using h)⟩
  · obtain ⟨k, h⟩ := norm (z + m) (by simp) 0 (by omega)
    exact ⟨.first, k, congrArg (Kind.chain m) (by simpa using h)⟩

theorem representative (H : Subgroup D) :
    ∃ n, ∃ c : Shape n, subgroup (code c) ∈ H.conjugateSubgroups := by
  obtain ⟨k, rfl⟩ := subgroup_bijective.surjective H
  cases k with
  | cycle m =>
    refine ⟨2 * m, .cycle (by simp), (kind_conj ..).mpr ⟨1, ?_⟩⟩
    change Kind.cycle m = Kind.cycle (2 * m / 2); congr 1; omega
  | chain m i =>
    obtain ⟨c, k, h⟩ := reflect_rep m i
    exact ⟨m, c, (kind_conj ..).mpr ⟨r k, h⟩⟩

private lemma parity {m : ℕ} (ev : 2 ∣ m) (g : D) (i : ZMod m) :
    ZMod.castHom ev (ZMod 2) (moved m g i) = ZMod.castHom ev (ZMod 2) i := by
  cases g <;> simp only [moved, map_sub, map_mul, map_ofNat]
  all_goals have eq : (2 : ZMod 2) = 0 := by decide
  all_goals
    rw [eq, zero_mul]
    first
    | exact sub_zero _
    | exact (by decide : ∀ v : ZMod 2, 0 - v = v) _

theorem distinct {n : ℕ} (c d : Shape n) :
    subgroup (code d) ∈ (subgroup (code c)).conjugateSubgroups ↔ c = d := by
  rw [kind_conj]; constructor
  · rintro ⟨g, h⟩; cases c <;> cases d
    all_goals try first | rfl | cases h
    all_goals rename_i even
    all_goals
      have eq := congrArg (ZMod.castHom even (ZMod 2)) (eq_of_heq (Kind.chain.inj h).2)
    all_goals rw [parity, map_one, map_zero] at eq
    all_goals contradiction
  · rintro rfl; refine ⟨r 0, ?_⟩; have h : red n 0 = 0 := (red n).map_zero
    cases c <;> simp [code, moveKind, moved, h]

private def shapeEquivEven {n : ℕ} (h : 2 ∣ n) : Shape n ≃ Fin 3 :=
  { toFun c :=
      match c with
      | .first => 0
      | .second _ => 1
      | .cycle _ => 2
    invFun j := ![Shape.first, Shape.second h, Shape.cycle h] j
    left_inv := by rintro (⟨⟩ | _ | _) <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

private def shapeEquivOdd {n : ℕ} (h : ¬2 ∣ n) : Shape n ≃ Unit :=
  { toFun _ := ()
    invFun _ := .first
    left_inv := by
      intro i
      cases i with
      | first => rfl
      | second h' => exact (h h').elim
      | cycle h' => exact (h h').elim
    right_inv _ := rfl }

/-- **Counting the connected covers of the wedge of two projective planes.**

There is one class over the ordered wedge in each odd degree and three in each positive even
degree. The infinite-sheeted covers also have three classes; their index parameter is zero.

Source: The classification is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
§1.3, Exercise 14, printed p. 80. -/
theorem class_count (n : ℕ) : Nat.card (Shape n) = if 2 ∣ n then 3 else 1 := by
  split_ifs with h
  · simpa using Nat.card_congr (shapeEquivEven h)
  · simpa using Nat.card_congr (shapeEquivOdd h)

end ProjectiveWedge
