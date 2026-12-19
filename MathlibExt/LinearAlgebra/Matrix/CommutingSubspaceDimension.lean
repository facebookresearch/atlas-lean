/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schur's dimension bound for commuting matrix spaces

A pairwise commuting complex linear subspace of matrices of positive order $n$ has dimension
at most $1+\lfloor n^2/4\rfloor$. Scalar matrices plus a balanced rectangular corner attain it.
No identity or closure under multiplication is assumed for the subspace in the upper bound.

## Main result

* `Matrix.isGreatest_finrank_commuting_subspace`: Schur's sharp bound.
-/

public section

namespace Matrix

open Module

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Weight := Lex (ℤ × ℤ)
private def tag (i : Fin n) : Weight := toLex ((i.val : ℤ), (i.val : ℤ) ^ 2)
private def wt (i j : Fin n) := tag i - tag j
private theorem chain (i j k : Fin n) : wt i j + wt j k = wt i k := by unfold wt; abel
private theorem wt_self (i : Fin n) : wt i i = 0 := sub_self _

-- Off the diagonal, a difference of indices and a difference of squares determine the pair.
private theorem separate {i j p q : Fin n} (h : wt i j = wt p q) (hn : i ≠ j) :
    i = p ∧ j = q := by
  have d := congrArg (fun t : Weight ↦ (ofLex t).1) h
  have e := congrArg (fun t : Weight ↦ (ofLex t).2) h
  change (i.val : ℤ) - j.val = (p.val : ℤ) - q.val at d
  change (i.val : ℤ) ^ 2 - (j.val : ℤ) ^ 2 = (p.val : ℤ) ^ 2 - (q.val : ℤ) ^ 2 at e
  have hd : (i.val : ℤ) - j.val ≠ 0 := sub_ne_zero.mpr fun he ↦ hn (Fin.ext (by exact_mod_cast he))
  rw [sq_sub_sq, sq_sub_sq, ← d] at e
  have hsum := mul_right_cancel₀ hd e
  constructor <;> apply Fin.ext <;> omega

private def Bound (A : Mat n) (t : Weight) := ∀ i j, A i j ≠ 0 → wt i j ≤ t
private abbrev Lead (A : Mat n) (i j : Fin n) := A i j ≠ 0 ∧ Bound A (wt i j)
private def part (A : Mat n) (t : Weight) : Mat n := of fun i j ↦ if wt i j = t then A i j else 0

private theorem has_lead {A : Mat n} (ha : A ≠ 0) : ∃ i j, Lead A i j := by
  classical
  let s := Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ 0
  have hs : s.Nonempty := by
    by_contra! h; apply ha; apply Matrix.ext; intro i j; by_contra he
    exact Finset.notMem_empty (i,j) (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  obtain ⟨⟨i,j⟩, hm, hmax⟩ := s.exists_max_image (fun p ↦ wt p.1 p.2) hs
  exact ⟨i, j, (Finset.mem_filter.mp hm).2, fun p q hpq ↦
    hmax (p,q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩)⟩

private theorem part_off {A : Mat n} {i j : Fin n} (hij : i ≠ j) :
    part A (wt i j) = single i j (A i j) := by
  apply Matrix.ext; intro p q; by_cases h : wt p q = wt i j
  · obtain ⟨rfl,rfl⟩ := separate h.symm hij; simp [part]
  · have ne : ¬ (i = p ∧ j = q) := by rintro ⟨rfl,rfl⟩; exact h rfl
    simp [part, h, ne]

private theorem part_zero (A : Mat n) : part A 0 = diagonal A.diag := by
  apply Matrix.ext; intro i j; by_cases he : i = j
  · subst j; simp [part, wt_self]
  · have hh : wt i j ≠ 0 := fun h ↦ he (separate (h.trans (wt_self j).symm) he).1
    simp [part, hh, he]

-- Weights add along matrix products. Consequently the top-weight parts of two commuting
-- matrices commute as well, even if a weight bound is not attained.
private theorem top_product {A B : Mat n} {s t : Weight} (ha : Bound A s) (hb : Bound B t) :
    part A s * part B t = part (A * B) (s + t) := by
  apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; by_cases h : wt i j = s + t
  · simp only [part, of_apply, h, ite_true, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro k _
    by_cases hA : A i k = 0
    · simp [hA]
    by_cases hB : B k j = 0
    · simp [hB]
    have a := ha i k hA; have b := hb k j hB; have eq := (chain i k j).trans h
    have hs := le_antisymm a (le_of_not_gt fun hh ↦ (add_lt_add_of_lt_of_le hh b).ne eq)
    have ht := le_antisymm b (le_of_not_gt fun hh ↦ (add_lt_add_of_le_of_lt a hh).ne eq)
    simp [hs, ht]
  · simp only [part, of_apply, ite_eq_right h]
    apply Finset.sum_eq_zero; intro k _
    by_cases hs : wt i k = s
    · have ht : wt k j ≠ t := fun ht ↦ h (by rw [← chain i k j, hs, ht])
      simp [ht]
    · simp [hs]

private theorem top_commute {A B : Mat n} {s t : Weight} (ha : Bound A s) (hb : Bound B t)
    (h : Commute A B) : Commute (part A s) (part B t) := by
  change _ * _ = _ * _; rw [top_product ha hb, top_product hb ha, h.eq, add_comm s t]

private abbrev Comms (V : Submodule ℂ (Mat n)) := ∀ A ∈ V, ∀ B ∈ V, Commute A B
private def Edge (V : Submodule ℂ (Mat n)) (i j : Fin n) := i ≠ j ∧ ∃ A ∈ V, Lead A i j

private theorem no_path {V : Submodule ℂ (Mat n)} (h : Comms V) {i j k : Fin n}
    (e₁ : Edge V i j) (e₂ : Edge V j k) : False := by
  obtain ⟨hij, A, ha, hA⟩ := e₁; obtain ⟨hjk, B, hb, hB⟩ := e₂
  have eq := (top_commute hA.2 hB.2 (h _ ha _ hb)).eq
  rw [part_off hij, part_off hjk] at eq
  have entry := congrFun (congrFun eq i) k
  rw [single_mul_apply_same, single_apply_same, single_mul_apply_of_ne _ _ _ _ _ hij] at entry
  exact mul_ne_zero hA.1 hB.1 entry

private theorem equal_diag {V : Submodule ℂ (Mat n)} (h : Comms V) {A : Mat n} (ha : A ∈ V)
    (hA : Bound A 0) {i j : Fin n} (hedge : Edge V i j) : A i i = A j j := by
  obtain ⟨hne, B, hb, hB⟩ := hedge
  have he := (top_commute hA hB.2 (h _ ha _ hb)).eq
  rw [part_zero, part_off hne] at he
  have ent := congrFun (congrFun he i) j
  rw [diagonal_mul, mul_diagonal, single_apply_same, mul_comm (B i j)] at ent
  exact mul_right_cancel₀ hB.1 ent

private theorem rectangular_bound (r n : ℕ) (hr : r ≤ n) : r * (n - r) ≤ n ^ 2 / 4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have h : r + (n-r) = n := Nat.add_sub_of_le hr
  nlinarith [sq_nonneg ((r : ℤ) - (↑(n-r) : ℤ))]

private theorem upper (V : Submodule ℂ (Mat n)) (h : Comms V) : finrank ℂ V ≤ 1 + n ^ 2 / 4 := by
  classical
  by_cases any : ∃ i j, Edge V i j
  · obtain ⟨a,b,eab⟩ := any
    let S (i : Fin n) := ∃ j, Edge V i j
    let D := {i // S i} × {j // ¬ S j}
    have dst {i j} (e : Edge V i j) : ¬ S j := fun ⟨k, f⟩ ↦ no_path h e f
    -- Every leading off-diagonal position is in S × Sᶜ. For such an edge keep the entry;
    -- use each unused position of the rectangle to record a difference of diagonal entries.
    -- If all these coordinates vanish, a nonzero matrix must lead on its diagonal. Along
    -- every actual edge the two diagonal entries then agree by commutation, and across every
    -- missing edge they agree by construction. Just one extra diagonal coordinate remains.
    let key (A : V) (p : D) := if Edge V p.1 p.2 then A.val p.1 p.2
      else A.val p.1 p.1 - A.val p.2 p.2
    let readout : V →ₗ[ℂ] ℂ × (D → ℂ) :=
      { toFun := fun A ↦ (A.val a a, key A)
        map_add' := by
          intro A B; refine Prod.ext ?_ ?_
          · rfl
          · funext p; change key (A+B) p = key A p + key B p
            dsimp only [key]; split_ifs <;> simp
            ring
        map_smul' := by
          intro c A; refine Prod.ext ?_ ?_
          · rfl
          · funext p; change key (c • A) p = c * key A p
            dsimp only [key]; split_ifs <;> simp [mul_sub] }
    have inj : Function.Injective readout := by
      apply LinearMap.ker_eq_bot.mp; rw [Submodule.eq_bot_iff]; intro A hA; by_contra hn
      have hz : readout A = 0 := hA
      have first : A.val a a = 0 := congrArg Prod.fst hz
      have keys (p : D) : key A p = 0 := congrFun (congrArg Prod.snd hz) p
      have edgezero {i j} (e : Edge V i j) : A.val i j = 0 := by
        simpa only [key, ite_eq_left e] using keys (⟨i, j, e⟩, ⟨j, dst e⟩)
      obtain ⟨i,j, lead⟩ := has_lead (A := A.val) (fun he ↦ hn (Subtype.ext he))
      have eq : i = j := by
        by_contra ne; exact lead.1 (edgezero ⟨ne,A.val,A.property,lead⟩)
      subst j
      have bd : Bound A.val 0 := (wt_self i) ▸ lead.2
      have across {u v : Fin n} (hu : S u) (hv : ¬ S v) : A.val u u = A.val v v := by
        by_cases e : Edge V u v
        · exact equal_diag h A.property bd e
        · exact sub_eq_zero.mp (by simpa only [key, ite_eq_right e] using keys (⟨u,hu⟩,⟨v,hv⟩))
      by_cases si : S i
      · exact lead.1 ((across si (dst eab)).trans ((across ⟨b,eab⟩ (dst eab)).symm.trans first))
      · exact lead.1 ((across ⟨b,eab⟩ si).symm.trans first)
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_subtype_compl, Fintype.card_fin] at le
    exact le.trans (Nat.add_le_add_left (rectangular_bound _ n
      ((Fintype.card_subtype_le S).trans_eq (Fintype.card_fin n))) 1)
  · let diagRead : V →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun A i ↦ A.val i i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have inj : Function.Injective diagRead := by
      apply LinearMap.ker_eq_bot.mp; rw [Submodule.eq_bot_iff]; intro A hA; by_contra hz
      obtain ⟨i,j,le⟩ := has_lead (A := A.val) (fun he ↦ hz (Subtype.ext he))
      by_cases e : i = j
      · subst j; exact le.1 (congrFun (show diagRead A = 0 from hA) i)
      · exact any ⟨i,j,e,A.val,A.property,le⟩
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi, Fintype.card_fin] at le
    apply le.trans; by_cases hn : n = 0
    · simp [hn]
    · have hb := rectangular_bound 1 n (by omega); simp only [one_mul] at hb; omega

private abbrev CornerIndex (n : ℕ) :=
  {i : Fin n // i.val < n / 2} × {j : Fin n // ¬ j.val < n / 2}

private def fill (x : CornerIndex n → ℂ) : Mat n := of fun i j ↦
  if h : i.val < n / 2 ∧ ¬ j.val < n / 2 then x (⟨i,h.1⟩,⟨j,h.2⟩) else 0

private theorem fill_outside (x : CornerIndex n → ℂ) {i j : Fin n}
    (h : ¬ (i.val < n / 2 ∧ ¬ j.val < n / 2)) : fill x i j = 0 := dite_eq_right h

private theorem fill_at (x : CornerIndex n → ℂ) (p : CornerIndex n) :
    fill x p.1 p.2 = x p := dite_eq_left ⟨p.1.property, p.2.property⟩

private theorem fill_mul (x y : CornerIndex n → ℂ) : fill x * fill y = 0 := by
  apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
  by_cases h : k.val < n / 2 <;> simp [fill,h]

private def pack (n : ℕ) : (ℂ × (CornerIndex n → ℂ)) →ₗ[ℂ] Mat n where
  toFun v := v.1 • 1 + fill v.2
  map_add' := by
    intro x y; apply Matrix.ext; intro i j
    simp only [Prod.fst_add, Prod.snd_add, add_smul, Matrix.add_apply]
    simp only [fill, of_apply]; split_ifs <;> simp
    ring
  map_smul' := by
    intro c x; apply Matrix.ext; intro i j
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, fill, of_apply]; split_ifs <;> simp

/-- **Scalar matrices plus a balanced corner.** This complex linear subspace of $M_n(\mathbb C)$
consists of matrices agreeing with a scalar multiple of the identity outside the upper-right
rectangle formed by the first $\lfloor n/2\rfloor$ rows and last $\lceil n/2\rceil$ columns.
The entries inside the rectangle are arbitrary.

Source: M. Omladič, H. Radjavi and K. Šivic, *On approximate commutativity of spaces of matrices*,
Linear Algebra Appl. 676 (2023), 251–266, [DOI](https://doi.org/10.1016/j.laa.2023.06.026); read in
[arXiv:2209.08074v2](https://arxiv.org/pdf/2209.08074v2), §1, p. 1, the displayed space $V_0$. -/
@[expose] def scalarCornerSubspace (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∃ c : ℂ, ∀ i j, ¬ (i.val < n / 2 ∧ ¬ j.val < n / 2) →
    A i j = (c • (1 : Matrix (Fin n) (Fin n) ℂ)) i j}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro A B ⟨c,hc⟩ ⟨d,hd⟩; refine ⟨c + d, fun i j h ↦ ?_⟩
    simp [hc i j h, hd i j h, add_mul]
  smul_mem' := by
    rintro k A ⟨c,hc⟩; refine ⟨k*c, fun i j h ↦ ?_⟩
    simp [Matrix.smul_apply, hc i j h, mul_assoc]

private theorem pack_range (n : ℕ) : (pack n).range = scalarCornerSubspace n := by
  apply le_antisymm
  · rintro A ⟨⟨c,x⟩,rfl⟩; refine ⟨c, fun i j h ↦ ?_⟩
    change (c • (1 : Mat n)) i j + fill x i j = _
    rw [fill_outside _ h, add_zero]
  · rintro A ⟨c,hc⟩; let x (p : CornerIndex n) := A p.1 p.2
    refine ⟨(c,x), ?_⟩; apply Matrix.ext; intro i j
    change (c • (1 : Mat n)) i j + fill x i j = _
    by_cases h : i.val < n / 2 ∧ ¬ j.val < n / 2
    · have ne : i ≠ j := fun eq ↦ h.2 (eq ▸ h.1)
      rw [show fill x i j = A i j from fill_at x (⟨i,h.1⟩,⟨j,h.2⟩)]
      simp [ne]
    · rw [fill_outside x h, add_zero]; exact (hc i j h).symm

private theorem half_product (n : ℕ) : n / 2 * (n - n / 2) = n ^ 2 / 4 := by
  let r := n / 2
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : n = r + r := by dsimp [r]; omega
    change r * (n-r) = n ^ 2 / 4; rw [hn, Nat.add_sub_cancel]
    rw [show (r+r)^2 = r*r*4 by ring, Nat.mul_div_cancel _ (by decide)]
  · have hn : n = r + r + 1 := by dsimp [r]; omega
    have sub : n-r = r+1 := by omega
    change r * (n-r) = n ^ 2 / 4
    rw [sub, hn, show (r+r+1)^2 = 1 + r*(r+1)*4 by ring, Nat.add_mul_div_right _ _ (by decide)]
    simp

/-- **Attainment of Schur's bound.** For positive $n$, the subspace of $M_n(\mathbb C)$ consisting
of scalar matrices plus matrices supported on the upper-right
$\lfloor n/2\rfloor\times\lceil n/2\rceil$ corner has complex dimension
$1+\lfloor n^2/4\rfloor$, and its members commute pairwise.

Source: Omladič–Radjavi–Šivic, *On approximate commutativity of spaces of matrices*, Linear
Algebra Appl. 676 (2023), 251–266, [DOI](https://doi.org/10.1016/j.laa.2023.06.026); read in
[arXiv:2209.08074v2](https://arxiv.org/pdf/2209.08074v2), §1, p. 1, the displayed model $V_0$.
The dimension and commutation are verified here. -/
theorem scalarCornerSubspace_attains {n : ℕ} (hn : 0 < n) :
    finrank ℂ (scalarCornerSubspace n) = 1 + n ^ 2 / 4 ∧
      ∀ A ∈ scalarCornerSubspace n, ∀ B ∈ scalarCornerSubspace n, Commute A B := by
  classical
  have hin : Function.Injective (pack n) := by
    apply LinearMap.ker_eq_bot.mp; rw [Submodule.eq_bot_iff]; rintro ⟨c,x⟩ hz
    have he : c • (1 : Mat n) + fill x = 0 := hz
    let i : Fin n := ⟨0,hn⟩
    have z : fill x i i = 0 := fill_outside x (fun h ↦ h.2 h.1)
    have hc : c = 0 := by simpa [z] using congrFun (congrFun he i) i
    subst c; simp only [zero_smul, zero_add] at he
    refine Prod.ext rfl ?_; funext p
    exact (fill_at x p).symm.trans (congrFun (congrFun he p.1) p.2)
  rw [← pack_range]; constructor
  · rw [LinearMap.finrank_range_of_inj hin, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_fin_lt_of_le (Nat.div_le_self _ _), half_product]
  · rintro _ ⟨⟨c,x⟩,rfl⟩ _ ⟨⟨d,y⟩,rfl⟩
    change Commute (c • (1 : Mat n) + fill x) (d • 1 + fill y)
    apply Commute.add_left
    · exact (Commute.one_left _).smul_left _
    · exact ((Commute.one_right _).smul_right _).add_right
        ((fill_mul x y).trans (fill_mul y x).symm : Commute (fill x) (fill y))

/-- **Schur's dimension bound for commuting matrices.** For $n\ge1$, the greatest dimension of a
complex linear subspace of $n\times n$ matrices whose members commute pairwise is
$1+\lfloor n^2/4\rfloor$. The subspace need not contain the identity or be closed under products.

Source: M. Omladič, H. Radjavi and K. Šivic, *On approximate commutativity of spaces of matrices*,
Linear Algebra Appl. 676 (2023), 251–266, [DOI](https://doi.org/10.1016/j.laa.2023.06.026); read in
[arXiv:2209.08074v2](https://arxiv.org/pdf/2209.08074v2#page=1), §1, p. 1, the case $k=0$,
where the maximum and balanced scalar-corner example are attributed to Schur [14]. -/
theorem isGreatest_finrank_commuting_subspace {n : ℕ} (hn : 0 < n) :
    IsGreatest {d : ℕ | ∃ V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
      (∀ A ∈ V, ∀ B ∈ V, Commute A B) ∧ finrank ℂ V = d} (1 + n ^ 2 / 4) := by
  obtain ⟨hd, hc⟩ := scalarCornerSubspace_attains hn
  exact ⟨⟨_, hc, hd⟩, fun _ ⟨V, hV, he⟩ ↦ he ▸ upper V hV⟩

end Matrix
