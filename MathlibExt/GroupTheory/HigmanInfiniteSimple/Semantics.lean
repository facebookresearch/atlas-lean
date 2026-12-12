/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Phi0
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.PermLift
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Generators
public import Mathlib.Data.List.Forall2

/-!
# What the tree and permutation elements do in the model

For a homomorphism `φ` to the permutations of Cantor space that sends six elements `g` to the
model generators, `ThompsonV.treeRule_Phi0` shows that `φ (Phi0 g T)` maps the `i`-th leaf cone
of the right vine with as many leaves as `T` onto the `i`-th leaf cone of `T`, by prefix
replacement, and `ThompsonV.permRule_S` shows that `φ (S σ)` permutes the leaf cones of a right
vine according to `σ`.
-/

@[expose] public section

namespace ThompsonV

open Cantor PrefixTree

/-- `f` maps the leaf cones of `A`, in order, onto those of `B` by prefix replacement. -/
def TreeRule (f : Equiv.Perm Cantor) (A B : PrefixTree) : Prop :=
  List.Forall₂ (Rule f) A.leaves B.leaves

private theorem forall₂_rule_mul {f g : Equiv.Perm Cantor} :
    ∀ {l₁ l₂ l₃ : List (List Bool)}, List.Forall₂ (Rule g) l₁ l₂ →
      List.Forall₂ (Rule f) l₂ l₃ → List.Forall₂ (Rule ⇑(f * g)) l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => .cons (h₁.comp h₂) (forall₂_rule_mul t₁ t₂)

theorem TreeRule.mul {f g : Equiv.Perm Cantor} {A B C : PrefixTree} (h₁ : TreeRule f B C)
    (h₂ : TreeRule g A B) : TreeRule (f * g) A C :=
  forall₂_rule_mul h₂ h₁

theorem TreeRule.one (A : PrefixTree) : TreeRule 1 A A := by
  unfold TreeRule
  induction A.leaves with
  | nil => exact .nil
  | cons w l ih => exact .cons (fun _ => rfl) ih

theorem TreeRule.size_eq {f : Equiv.Perm Cantor} {A B : PrefixTree} (h : TreeRule f A B) :
    A.size = B.size := by
  rw [← length_leaves, ← length_leaves]
  exact h.length_eq

theorem TreeRule.node_leaf {f : Equiv.Perm Cantor} {A B : PrefixTree} (h : TreeRule f A B) :
    TreeRule (iota [true] f) (node leaf A) (node leaf B) := by
  unfold TreeRule at *
  simp only [leaves_node, leaves_leaf, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  refine .cons (fun q => iota_of_ne (by simp [take]) f) ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ hr => hr.iota [true]

theorem TreeRule.split {f : Equiv.Perm Cantor} {A B : PrefixTree} (h : TreeRule f A B) {j : ℕ}
    (hj : j < A.size) : TreeRule f (A.split j) (B.split j) := by
  have hB : j < B.size := h.size_eq ▸ hj
  unfold TreeRule at *
  rw [leaves_split hj, leaves_split hB]
  have hj' : j < A.leaves.length := by rw [length_leaves]; exact hj
  have hjB : j < B.leaves.length := by rw [length_leaves]; exact hB
  have hr : Rule f A.leaves[j] B.leaves[j] := (List.forall₂_iff_get.mp h).2 j hj' hjB
  refine List.rel_append (List.rel_append (List.forall₂_take j h) ?_) (List.forall₂_drop _ h)
  exact .cons (hr.append _) (.cons (hr.append _) .nil)

/-! ### Thompson's group `F` elements in the model -/

private theorem x0_inv_rule_f (w : List Bool) : Rule ⇑(x0⁻¹) (false :: w) (false :: false :: w) :=
  fun q => by simp

private theorem x0_inv_rule_tf (w : List Bool) :
    Rule ⇑(x0⁻¹) (true :: false :: w) (false :: true :: w) := fun q => by simp

private theorem x0_inv_rule_tt (w : List Bool) : Rule ⇑(x0⁻¹) (true :: true :: w) (true :: w) :=
  fun q => by simp

/-- `x₀⁻¹` maps the leaf cones of the right vine with `c + 3` leaves onto those of the right vine
with `c + 2` leaves split at its first leaf. -/
private theorem treeRule_x0_inv (c : ℕ) :
    TreeRule x0⁻¹ (vine (c + 2)) ((vine (c + 1)).split 0) := by
  unfold TreeRule
  simp only [vine_succ]
  rw [split_node_of_lt (by simp)]
  simp only [leaves_node, leaves_leaf, split_leaf_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.map_map]
  refine .cons (x0_inv_rule_f []) (.cons (x0_inv_rule_tf []) ?_)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  induction (vine c).leaves with
  | nil => exact .nil
  | cons w l ih => exact .cons (x0_inv_rule_tt w) ih

private theorem treeRule_x_inv (j c : ℕ) :
    TreeRule (iota (List.replicate j true) x0⁻¹) (vine (j + c + 2))
      ((vine (j + c + 1)).split j) := by
  induction j with
  | zero => simpa [iota_nil] using treeRule_x0_inv c
  | succ j ih =>
    have e1 : j + 1 + c + 2 = (j + c + 2) + 1 := by omega
    have e2 : j + 1 + c + 1 = (j + c + 1) + 1 := by omega
    rw [e1, e2, vine_succ, vine_succ, split_node_of_le (by simp), size_leaf,
      Nat.add_sub_cancel, List.replicate_succ, ← List.singleton_append, iota_append]
    exact ih.node_leaf

variable {G : Type*} [Group G] {g : Gens G} {φ : G →* Equiv.Perm Cantor}

private theorem map_x (hφ : g.map φ = modelGens) (n : ℕ) :
    φ (g.x n) = iota (List.replicate n true) x0 := by
  rw [← Gens.x_map, hφ, modelGens_x]

private theorem map_t (hφ : g.map φ = modelGens) (n : ℕ) :
    φ (g.t n) = iota (List.replicate n true) t0 := by
  rw [← Gens.t_map, hφ, modelGens_t]

private theorem map_u (hφ : g.map φ = modelGens) (n : ℕ) :
    φ (g.u n) = iota (List.replicate n true) u0 := by
  rw [← Gens.u_map, hφ, modelGens_u]

/-- If `φ` sends `g` to the model generators and `j < k`, then `φ (E k j)` maps the leaf cones
of the right vine with `k + 1` leaves onto those of the right vine with `k` leaves split at leaf
`j`. -/
theorem treeRule_E (hφ : g.map φ = modelGens) {k j : ℕ} (hj : j < k) :
    TreeRule (φ (g.E k j)) (vine k) ((vine (k - 1)).split j) := by
  unfold Gens.E
  split_ifs with h
  · obtain ⟨c, rfl⟩ : ∃ c, k = j + c + 2 := ⟨k - j - 2, by omega⟩
    rw [map_inv, map_x hφ, ← map_inv, show j + c + 2 - 1 = j + c + 1 by omega]
    exact treeRule_x_inv j c
  · obtain rfl : j = k - 1 := by omega
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    rw [map_one, show c + 1 - 1 = c by omega, split_vine_last]
    exact TreeRule.one _

/-- **The tree elements in the model.** If `φ` sends `g` to the model generators and `g`
satisfies the relations `x j * x n * (x j)⁻¹ = x (n + 1)` for `j < n` of Thompson's group `F`, then
`φ (Phi0 g T)` maps the `i`-th leaf cone of the right vine with as many leaves as `T` onto the
`i`-th leaf cone of `T`. This lemma is derived here. -/
theorem treeRule_Phi0 (hφ : g.map φ = modelGens)
    (hF : ∀ j n, j < n → g.x j * g.x n * (g.x j)⁻¹ = g.x (n + 1)) (T : PrefixTree) :
    TreeRule (φ (Phi0 g T)) (vine (T.size - 1)) T := by
  have hr : SplitReach leaf T := SplitReach.of_refines (refines_leaf T)
  induction hr with
  | refl => rw [Phi0_leaf, map_one]; exact TreeRule.one _
  | step hr i hi ih =>
    rename_i U
    rw [Phi0_split hF U i hi, map_mul, size_split hi, Nat.add_sub_cancel]
    have hU : (vine (U.size - 1)).size = U.size := by
      rw [size_vine]; have := size_pos U; omega
    have h1 := ih.split (j := i) (by rw [hU]; exact hi)
    exact h1.mul (treeRule_E hφ hi)

/-! ### Permutations of the leaves of a right vine -/

/-- The `i`-th leaf address of the right vine with `c + 1` leaves. -/
def vineLeaf (c i : ℕ) : List Bool :=
  if i < c then List.replicate i true ++ [false] else List.replicate c true

/-- `f` permutes the leaf cones of the right vine with `c + 1` leaves according to `σ`. -/
def PermRule (f : Equiv.Perm Cantor) (c : ℕ) (σ : Equiv.Perm (Fin (c + 1))) : Prop :=
  ∀ i : Fin (c + 1), Rule f (vineLeaf c i) (vineLeaf c (σ i))

private theorem rep_append_incomp {a b : ℕ} (hab : a < b) (r s : List Bool) :
    Incomp (List.replicate a true ++ false :: r) (List.replicate b true ++ s) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  constructor
  · intro h
    have h' := h.getElem (i := a) (by simp)
    simp [List.replicate_add] at h'
  · intro h
    have h' := h.getElem (i := a) (by simp [List.replicate_add])
    simp [List.replicate_add] at h'

private theorem rule_self_of_incomp {a b w : List Bool} (ha : Incomp w a) (hb : Incomp w b) :
    Rule (swapCones a b) w w := by
  intro q
  refine swapCones_of_ne ?_ ?_
  · intro h
    rcases prefix_or_prefix_of_take h (take_pre w q) with h' | h'
    · exact ha.2 h'
    · exact ha.1 h'
  · intro h
    rcases prefix_or_prefix_of_take h (take_pre w q) with h' | h'
    · exact hb.2 h'
    · exact hb.1 h'

private theorem vineLeaf_of_lt {c i : ℕ} (h : i < c) :
    vineLeaf c i = List.replicate i true ++ false :: [] := by
  simp [vineLeaf, h]

private theorem vineLeaf_self (c : ℕ) : vineLeaf c c = List.replicate c true ++ [] := by
  simp [vineLeaf]

private theorem rep_succ_append (m : ℕ) (r : List Bool) :
    List.replicate m true ++ true :: r = List.replicate (m + 1) true ++ r := by
  simp [List.replicate_succ']

theorem PermRule.mul {f f' : Equiv.Perm Cantor} {c : ℕ} {σ τ : Equiv.Perm (Fin (c + 1))}
    (h : PermRule f c σ) (h' : PermRule f' c τ) : PermRule (f * f') c (σ * τ) :=
  fun i => (h' i).comp (h (τ i))

/-- The swap of the cones `1ᵐ0` and `1ᵐ⁺¹0` exchanges the leaves `m` and `m + 1` of a right vine
with more than `m + 2` leaves. -/
theorem permRule_swap_t {c m : ℕ} (hm : m + 2 ≤ c) :
    PermRule (iota (List.replicate m true) t0) c
      (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩) := by
  have hi := incomp_t0.append (List.replicate m true)
  rw [t0, iota_swapCones incomp_t0]
  rw [rep_succ_append] at hi ⊢
  intro i
  by_cases h1 : (i : ℕ) = m
  · have : i = ⟨m, by omega⟩ := Fin.ext h1
    rw [this]
    rw [Equiv.swap_apply_left]
    simp only [vineLeaf_of_lt (show m < c by omega), vineLeaf_of_lt (show m + 1 < c by omega)]
    exact swapCones_pre_left hi
  by_cases h2 : (i : ℕ) = m + 1
  · have : i = ⟨m + 1, by omega⟩ := Fin.ext h2
    rw [this]
    rw [Equiv.swap_apply_right]
    simp only [vineLeaf_of_lt (show m < c by omega), vineLeaf_of_lt (show m + 1 < c by omega)]
    exact swapCones_pre_right hi
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))]
  have hic := i.2
  rcases lt_or_ge (i : ℕ) m with h | h
  · rw [vineLeaf_of_lt (show (i : ℕ) < c by omega)]
    exact rule_self_of_incomp (rep_append_incomp h _ _) (rep_append_incomp (by omega) _ _)
  · by_cases h3 : (i : ℕ) < c
    · rw [vineLeaf_of_lt h3]
      exact rule_self_of_incomp (rep_append_incomp (by omega) _ _).symm
        (rep_append_incomp (by omega) _ _).symm
    · rw [show (i : ℕ) = c by omega, vineLeaf_self]
      exact rule_self_of_incomp (rep_append_incomp (by omega) _ _).symm
        (rep_append_incomp (by omega) _ _).symm

/-- The swap of the cones `1ᵐ0` and `1ᵐ⁺¹` exchanges the last two leaves of the right vine with
`m + 2` leaves. -/
theorem permRule_swap_u (m : ℕ) :
    PermRule (iota (List.replicate m true) u0) (m + 1)
      (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩) := by
  have hi := incomp_u0.append (List.replicate m true)
  rw [u0, iota_swapCones incomp_u0]
  rw [rep_succ_append] at hi ⊢
  intro i
  by_cases h1 : (i : ℕ) = m
  · have : i = ⟨m, by omega⟩ := Fin.ext h1
    rw [this]
    rw [Equiv.swap_apply_left]
    simp only [vineLeaf_of_lt (show m < m + 1 by omega), vineLeaf_self]
    exact swapCones_pre_left hi
  by_cases h2 : (i : ℕ) = m + 1
  · have : i = ⟨m + 1, by omega⟩ := Fin.ext h2
    rw [this]
    rw [Equiv.swap_apply_right]
    simp only [vineLeaf_of_lt (show m < m + 1 by omega), vineLeaf_self]
    exact swapCones_pre_right hi
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))]
  have hic := i.2
  rw [vineLeaf_of_lt (show (i : ℕ) < m + 1 by omega)]
  exact rule_self_of_incomp (rep_append_incomp (by omega) _ _)
    (rep_append_incomp (by omega) _ _)

/-- **The permutation elements in the model.** If `φ` sends `g` to the model generators and `g`
satisfies the relation families `ThompsonV.Gens.Families`, then `φ (S σ)` permutes the leaf cones
of the right vine with `c + 1` leaves according to `σ`. This lemma is derived here. -/
theorem permRule_S (hφ : g.map φ = modelGens) (hg : g.Families) (c : ℕ)
    (σ : Equiv.Perm (Fin (c + 1))) : PermRule (φ (g.S hg (c + 1) σ)) c σ := by
  have hσ : σ ∈ Submonoid.closure
      (Set.range fun i : Fin c => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction with
  | mem τ hτ =>
    obtain ⟨i, rfl⟩ := hτ
    have e : (Equiv.swap i.castSucc i.succ : Equiv.Perm (Fin (c + 1))) =
        Equiv.swap ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ := rfl
    dsimp only
    rw [e, Gens.S_swap]
    split_ifs with h
    · rw [map_t hφ]
      exact permRule_swap_t (by omega)
    · obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m ∧ c = m + 1 := ⟨i, rfl, by omega⟩
      rw [map_u hφ]
      obtain ⟨h1, rfl⟩ := hm
      simp only [h1]
      exact permRule_swap_u m
  | one => rw [map_one, map_one]; exact fun i => fun _ => rfl
  | mul σ τ _ _ hσ hτ => rw [map_mul, map_mul]; exact hσ.mul hτ

end ThompsonV
