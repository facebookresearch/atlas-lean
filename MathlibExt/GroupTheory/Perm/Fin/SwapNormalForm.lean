/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.ApplyFun

/-!
# A normal form for permutations of `Fin n` as products of transpositions

Every permutation `σ` of `Fin n` is, in exactly one way, a product of transpositions
`swap a₁ b₁ * swap a₂ b₂ * ⋯` with `aᵢ < bᵢ` and `b₁ > b₂ > ⋯` strictly decreasing.

Existence: if `σ` moves the last element, peel off `swap (σ (last n)) (last n)` and recurse on the
restriction of the remaining permutation to `Fin n`. Uniqueness: the largest `b` must be where
`σ` sends the last element, and the rest of the list factors the restriction.

## Main results

* `Equiv.Perm.existsUnique_swap_list_prod_eq`: existence and uniqueness of the normal form.
-/

@[expose] public section

open Equiv


private theorem perm_ne_last_of_fixes_last {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) (x : Fin n) :
    (σ (Fin.castSucc x)) ≠ Fin.last n := by
  intro heq
  have := σ.injective (heq.trans h.symm)
  exact (Fin.castSucc_lt_last x).ne this

private theorem perm_inv_ne_last_of_fixes_last {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) (x : Fin n) :
    (σ⁻¹ (Fin.castSucc x)) ≠ Fin.last n := by
  intro heq
  have h2 : σ⁻¹ (Fin.last n) = Fin.last n := by apply_fun σ; simp [h]
  have := σ⁻¹.injective (heq.trans h2.symm)
  exact (Fin.castSucc_lt_last x).ne this

private noncomputable def restrictLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun x := (σ (Fin.castSucc x)).castPred (perm_ne_last_of_fixes_last σ h x)
  invFun x := (σ⁻¹ (Fin.castSucc x)).castPred (perm_inv_ne_last_of_fixes_last σ h x)
  left_inv x := by apply Fin.castSucc_injective; simp [Fin.castSucc_castPred]
  right_inv x := by apply Fin.castSucc_injective; simp [Fin.castSucc_castPred]

private theorem castSucc_restrictLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) (x : Fin n) :
    Fin.castSucc (restrictLast σ h x) = σ (Fin.castSucc x) := by
  simp [restrictLast, Fin.castSucc_castPred]

private theorem swap_last_fixes_last {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (Equiv.swap (σ (Fin.last n)) (Fin.last n) * σ) (Fin.last n) = Fin.last n := by
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private noncomputable def jmList : (n : ℕ) → Equiv.Perm (Fin n) → List (Fin n × Fin n)
  | 0, _ => []
  | n + 1, σ =>
    if h : σ (Fin.last n) = Fin.last n then
      (jmList n (restrictLast σ h)).map (fun p => (Fin.castSucc p.1, Fin.castSucc p.2))
    else
      (σ (Fin.last n), Fin.last n) ::
        (jmList n (restrictLast (Equiv.swap (σ (Fin.last n)) (Fin.last n) * σ)
          (swap_last_fixes_last σ))).map
          (fun p => (Fin.castSucc p.1, Fin.castSucc p.2))

private theorem jmList_prop1 : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    ∀ p ∈ jmList n σ, p.1 < p.2 := by
  intro n
  induction n with
  | zero => intro σ p hp; simp [jmList] at hp
  | succ n ih =>
    intro σ p hp
    simp only [jmList] at hp
    split at hp
    case isTrue h =>
      rw [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact Fin.castSucc_lt_castSucc_iff.mpr (ih _ q hq)
    case isFalse h =>
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact lt_of_le_of_ne (Fin.le_last _) h
      · rw [List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact Fin.castSucc_lt_castSucc_iff.mpr (ih _ q hq)

private theorem jmList_prop2 : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    (jmList n σ).Pairwise (fun a b => a.2 > b.2) := by
  intro n
  induction n with
  | zero => intro σ; simp [jmList]
  | succ n ih =>
    intro σ
    simp only [jmList]
    split
    case isTrue h =>
      rw [List.pairwise_map]
      exact (ih _).imp (fun {a b} hab => Fin.castSucc_lt_castSucc_iff.mpr hab)
    case isFalse h =>
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro q hq
        rw [List.mem_map] at hq
        obtain ⟨r, _, rfl⟩ := hq
        exact Fin.castSucc_lt_last r.2
      · rw [List.pairwise_map]
        exact (ih _).imp (fun {a b} hab => Fin.castSucc_lt_castSucc_iff.mpr hab)

private theorem swap_castSucc_eq {n : ℕ} (a b x : Fin n) :
    Equiv.swap (Fin.castSucc a) (Fin.castSucc b) (Fin.castSucc x) =
    Fin.castSucc (Equiv.swap a b x) := by
  rcases eq_or_ne x a with rfl | hxa
  · simp [Equiv.swap_apply_left]
  rcases eq_or_ne x b with rfl | hxb
  · simp [Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective _ |>.ne hxa)
        (Fin.castSucc_injective _ |>.ne hxb),
      Equiv.swap_apply_of_ne_of_ne hxa hxb]

private theorem prod_castSucc_apply {n : ℕ} (l : List (Fin n × Fin n)) (x : Fin n) :
    (l.map (fun p => Equiv.swap (Fin.castSucc p.1) (Fin.castSucc p.2))).prod (Fin.castSucc x) =
    Fin.castSucc ((l.map (fun p => Equiv.swap p.1 p.2)).prod x) := by
  induction l with
  | nil => simp
  | cons p l ihl =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ihl]
    exact swap_castSucc_eq p.1 p.2 _

private theorem prod_castSucc_last {n : ℕ} (l : List (Fin n × Fin n)) :
    (l.map (fun p => Equiv.swap (Fin.castSucc p.1) (Fin.castSucc p.2))).prod (Fin.last n) =
    Fin.last n := by
  induction l with
  | nil => simp
  | cons p l ihl =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ihl]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last p.1).ne' (Fin.castSucc_lt_last p.2).ne'

private theorem map_map_eq {n : ℕ} (l : List (Fin n × Fin n)) :
    List.map (fun p => Equiv.swap p.1 p.2)
      (List.map (fun p : Fin n × Fin n => (Fin.castSucc p.1, Fin.castSucc p.2)) l) =
    List.map (fun p : Fin n × Fin n => Equiv.swap (Fin.castSucc p.1) (Fin.castSucc p.2)) l := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

private theorem jmList_prop3 : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    ((jmList n σ).map (fun p => Equiv.swap p.1 p.2)).prod = σ := by
  intro n
  induction n with
  | zero => intro σ; ext x; exact Fin.elim0 x
  | succ n ih =>
    intro σ
    simp only [jmList]
    split
    case isTrue h =>
      rw [map_map_eq]; ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [prod_castSucc_last, h]
      · intro y; simp only [prod_castSucc_apply, ih, castSucc_restrictLast]
    case isFalse h =>
      simp only [List.map_cons, List.prod_cons]; rw [map_map_eq]; ext x
      simp only [Equiv.Perm.mul_apply]
      refine Fin.lastCases ?_ ?_ x
      · simp [prod_castSucc_last, Equiv.swap_apply_right]
      · intro y
        simp only [prod_castSucc_apply, ih, castSucc_restrictLast, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_self]

private theorem prod_fixes_last_of_b_lt {n : ℕ} :
    ∀ (l : List (Fin (n+1) × Fin (n+1))),
    (∀ q ∈ l, q.1 < q.2) → (∀ q ∈ l, q.2 < Fin.last n) →
    (l.map (fun p => Equiv.swap p.1 p.2)).prod (Fin.last n) = Fin.last n := by
  intro l
  induction l with
  | nil => intros; simp
  | cons hd tl ihl =>
    intro h1 hb
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [ihl (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
         (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
    apply Equiv.swap_apply_of_ne_of_ne
    · exact Ne.symm (lt_trans (h1 hd List.mem_cons_self) (hb hd List.mem_cons_self)).ne
    · exact Ne.symm (hb hd List.mem_cons_self).ne

private theorem all_b_lt_of_prod_fixes_last' {n : ℕ} :
    ∀ (l : List (Fin (n+1) × Fin (n+1))),
    (∀ q ∈ l, q.1 < q.2) →
    (l.Pairwise (fun a b => a.2 > b.2)) →
    ((l.map (fun p => Equiv.swap p.1 p.2)).prod (Fin.last n) = Fin.last n) →
    ∀ q ∈ l, q.2 < Fin.last n := by
  intro l h1 hpw hprod_fix q hq
  by_contra hge
  simp only [not_lt] at hge
  have hqeq : q.2 = Fin.last n := le_antisymm (Fin.le_last _) hge
  induction l with
  | nil => simp at hq
  | cons hd tl _ =>
    rcases List.mem_cons.mp hq with rfl | hq'
    · have htl_b_lt : ∀ r ∈ tl, r.2 < Fin.last n := by
        intro r hr
        have := (List.pairwise_cons.mp hpw).1 r hr
        rw [hqeq] at this; exact this
      have htl_h1 : ∀ r ∈ tl, r.1 < r.2 := fun r hr => h1 r (List.mem_cons_of_mem _ hr)
      have ptl := prod_fixes_last_of_b_lt tl htl_h1 htl_b_lt
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply] at hprod_fix
      rw [ptl, hqeq, Equiv.swap_apply_right] at hprod_fix
      exact absurd hprod_fix (Ne.symm (hqeq ▸ h1 q List.mem_cons_self).ne')
    · have := (List.pairwise_cons.mp hpw).1 q hq'
      rw [hqeq] at this
      exact absurd (Fin.le_last hd.2) (not_le.mpr this)

private theorem exists_lift_list {n : ℕ} :
    ∀ (l : List (Fin (n+1) × Fin (n+1))),
    (∀ q ∈ l, q.1 < q.2) → (∀ q ∈ l, q.2 < Fin.last n) →
    ∃ l' : List (Fin n × Fin n),
      l = l'.map (fun p => (Fin.castSucc p.1, Fin.castSucc p.2)) ∧
      (∀ q ∈ l', q.1 < q.2) := by
  intro l
  induction l with
  | nil => intros; exact ⟨[], rfl, fun _ h => by simp at h⟩
  | cons hd tl ihl =>
    intro h1 hb
    have hhd1 := h1 hd List.mem_cons_self
    have hhdb := hb hd List.mem_cons_self
    have ha_lt : hd.1 < Fin.last n := lt_trans hhd1 hhdb
    obtain ⟨l', hl'eq, hl'1⟩ := ihl
      (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
      (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    refine ⟨(Fin.castPred hd.1 ha_lt.ne, Fin.castPred hd.2 hhdb.ne) :: l', ?_, ?_⟩
    · simp only [List.map_cons, Fin.castSucc_castPred]
      exact List.cons_eq_cons.mpr ⟨Prod.ext rfl rfl, hl'eq⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact_mod_cast hhd1
      · exact hl'1 q hq'

private theorem pairwise_of_map_castSucc {n : ℕ} (l' : List (Fin n × Fin n))
    (hpw : (l'.map (fun p => (Fin.castSucc p.1, Fin.castSucc p.2))).Pairwise
      (fun a b => a.2 > b.2)) :
    l'.Pairwise (fun a b => a.2 > b.2) := by
  rw [List.pairwise_map] at hpw
  exact hpw.imp (fun {a b} h => Fin.castSucc_lt_castSucc_iff.mp h)

private theorem prod_lift_eq_restrictLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hfix : σ (Fin.last n) = Fin.last n)
    (l' : List (Fin n × Fin n))
    (h3 : ((l'.map (fun p => (Fin.castSucc p.1, Fin.castSucc p.2))).map
      (fun p => Equiv.swap p.1 p.2)).prod = σ) :
    (l'.map (fun p => Equiv.swap p.1 p.2)).prod = restrictLast σ hfix := by
  have h3' : (l'.map (fun p => Equiv.swap (Fin.castSucc p.1) (Fin.castSucc p.2))).prod = σ := by
    rw [← map_map_eq]; exact h3
  apply Equiv.Perm.ext; intro x
  have key : Fin.castSucc ((l'.map (fun p => Equiv.swap p.1 p.2)).prod x) =
      σ (Fin.castSucc x) := by
    rw [← prod_castSucc_apply, h3']
  exact Fin.castSucc_injective _ (key.trans (castSucc_restrictLast σ hfix x).symm)

private theorem jmList_unique : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n))
    (l : List (Fin n × Fin n)),
    (∀ q ∈ l, q.1 < q.2) →
    l.Pairwise (fun a b => a.2 > b.2) →
    (l.map (fun p => Equiv.swap p.1 p.2)).prod = σ →
    l = jmList n σ := by
  intro n
  induction n with
  | zero =>
    intro σ l _ _ _
    match l with
    | [] => simp [jmList]
    | ⟨a, _⟩ :: _ => exact Fin.elim0 a
  | succ n ih =>
    intro σ l h1 hpw h3
    simp only [jmList]
    split
    case isTrue hfix =>
      have hprod_fix : (l.map (fun p => Equiv.swap p.1 p.2)).prod (Fin.last n) =
          Fin.last n := by rw [h3, hfix]
      have hblt := all_b_lt_of_prod_fixes_last' l h1 hpw hprod_fix
      obtain ⟨l', hl'eq, hl'1⟩ := exists_lift_list l h1 hblt
      rw [hl'eq]; congr 1
      have hpw' : l'.Pairwise (fun a b => a.2 > b.2) :=
        pairwise_of_map_castSucc l' (hl'eq ▸ hpw)
      have hprod : (l'.map (fun p => Equiv.swap p.1 p.2)).prod = restrictLast σ hfix := by
        apply prod_lift_eq_restrictLast
        have h3' := h3; rw [hl'eq] at h3'; exact h3'
      exact ih _ l' hl'1 hpw' hprod
    case isFalse hfix =>
      have hprod_ne : (l.map (fun p => Equiv.swap p.1 p.2)).prod (Fin.last n) ≠
          Fin.last n := by rw [h3]; exact hfix
      have hne : l ≠ [] := by
        intro heq; rw [heq, List.map_nil, List.prod_nil] at hprod_ne; simp at hprod_ne
      match l, hne, h1, hpw, h3, hprod_ne with
      | hd :: tl, _, h1, hpw, h3, hprod_ne =>
        have hp2 : hd.2 = Fin.last n := by
          by_contra hp2ne
          have hp2lt : hd.2 < Fin.last n := lt_of_le_of_ne (Fin.le_last _) hp2ne
          have hall_b_lt : ∀ q ∈ (hd :: tl), q.2 < Fin.last n := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hp2lt
            · exact lt_trans ((List.pairwise_cons.mp hpw).1 q hq') hp2lt
          exact hprod_ne (prod_fixes_last_of_b_lt (hd :: tl) h1 hall_b_lt)
        have htl_b_lt : ∀ r ∈ tl, r.2 < Fin.last n := by
          intro r hr
          have := (List.pairwise_cons.mp hpw).1 r hr
          rw [hp2] at this; exact this
        have htl_h1 : ∀ r ∈ tl, r.1 < r.2 := fun r hr => h1 r (List.mem_cons_of_mem _ hr)
        have ptl := prod_fixes_last_of_b_lt tl htl_h1 htl_b_lt
        have hp1 : hd.1 = σ (Fin.last n) := by
          have h3last : ((hd :: tl).map (fun p => Equiv.swap p.1 p.2)).prod (Fin.last n) =
              σ (Fin.last n) := by rw [h3]
          simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply] at h3last
          rw [ptl, hp2, Equiv.swap_apply_right] at h3last
          exact h3last
        have hdeq : hd = (σ (Fin.last n), Fin.last n) := Prod.ext hp1 hp2
        rw [hdeq]; simp only [List.cons.injEq, true_and]
        have htl_hpw : tl.Pairwise (fun a b => a.2 > b.2) := (List.pairwise_cons.mp hpw).2
        have htl_prod : (tl.map (fun p => Equiv.swap p.1 p.2)).prod =
            Equiv.swap (σ (Fin.last n)) (Fin.last n) * σ := by
          have h3' : ((hd :: tl).map (fun p => Equiv.swap p.1 p.2)).prod = σ := h3
          rw [hdeq] at h3'
          simp only [List.map_cons, List.prod_cons] at h3'
          have := congr_arg (Equiv.swap (σ (Fin.last n)) (Fin.last n) * ·) h3'
          simp only [← mul_assoc, Equiv.swap_mul_self, one_mul] at this
          exact this
        have htl_fixes : (Equiv.swap (σ (Fin.last n)) (Fin.last n) * σ) (Fin.last n) =
            Fin.last n := swap_last_fixes_last σ
        have htl_prod_fix : (tl.map (fun p => Equiv.swap p.1 p.2)).prod (Fin.last n) =
            Fin.last n := by rw [htl_prod, htl_fixes]
        have htl_blt := all_b_lt_of_prod_fixes_last' tl htl_h1 htl_hpw htl_prod_fix
        obtain ⟨l', hl'eq, hl'1⟩ := exists_lift_list tl htl_h1 htl_blt
        rw [hl'eq]; congr 1
        have hpw' : l'.Pairwise (fun a b => a.2 > b.2) :=
          pairwise_of_map_castSucc l' (hl'eq ▸ htl_hpw)
        have hprod : (l'.map (fun p => Equiv.swap p.1 p.2)).prod =
            restrictLast (Equiv.swap (σ (Fin.last n)) (Fin.last n) * σ) htl_fixes := by
          apply prod_lift_eq_restrictLast
          have htl_prod' := htl_prod; rw [hl'eq] at htl_prod'; exact htl_prod'
        exact ih _ l' hl'1 hpw' hprod

namespace Equiv.Perm

/-- Every permutation `σ` of `Fin n` is the product of a unique list of transpositions
`swap p.1 p.2` with `p.1 < p.2` for each pair and strictly decreasing second components. -/
theorem existsUnique_swap_list_prod_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃! l : List (Fin n × Fin n),
      (∀ p ∈ l, p.1 < p.2) ∧
      l.Pairwise (fun a b => a.2 > b.2) ∧
      (l.map (fun p => Equiv.swap p.1 p.2)).prod = σ := by
  refine ⟨jmList n σ, ⟨jmList_prop1 n σ, jmList_prop2 n σ, jmList_prop3 n σ⟩, ?_⟩
  intro l ⟨h1, h2, h3⟩
  exact jmList_unique n σ l h1 h2 h3

end Equiv.Perm
