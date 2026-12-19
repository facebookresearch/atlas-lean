/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CyclicPatternAvoidingStacks
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Marcus–Tardos theorem

Every `k × k` permutation matrix has a linear extremal bound: `n × n` binary matrices
avoiding it have at most `C * n` ones. The proof contracts `m × m` blocks, bounds tall
and wide blocks by a powerset pigeonhole argument, and closes a strong induction for the
remaining blocks. It provides `ContainsPermutationMatrix`, `binaryMatrixOneCount` and
`exists_linear_bound_of_avoidsPermutationMatrix`.

Source: Adam Marcus and Gábor Tardos, *Excluded Permutation Matrices and the
Stanley–Wilf Conjecture*, Journal of Combinatorial Theory, Series A 107(1)
(2004), 153–160, Theorem 1.
-/

@[expose] public section

namespace MetaMathlibExt

/-- A binary matrix contains the permutation matrix with ones at `(i, π i)` if there
are increasing selected rows with a one in each selected column, whose sequence has
relative order `π`. Both sequences have length `k`, so `ContainsPatternSeq` uses the
whole column sequence. Other entries of the selected submatrix are unrestricted. -/
def ContainsPermutationMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ r c : Fin k → Fin n, StrictMono r ∧
    (∀ i, A (r i) (c i) = true) ∧
    ContainsPatternSeq (List.ofFn fun i => (c i).val) (List.ofFn fun i => (π i).val)

/-- The number of one entries in a square binary matrix. -/
def binaryMatrixOneCount {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij => A ij.1 ij.2 = true).card

private theorem ofFn_getD_eq {k : ℕ} (f : Fin k → ℕ) (i : ℕ) (h : i < k) :
    (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  have hlen : i < (List.ofFn f).length := by simp [List.length_ofFn, h]
  have h1 : (List.ofFn f).getD i 0 = (List.ofFn f)[i] :=
    List.getD_eq_getElem _ _ hlen
  rw [h1]
  exact List.getElem_ofFn hlen

private theorem sameRelativeOrder_ofFn_iff {k : ℕ} (f g : Fin k → ℕ) :
    SameRelativeOrder (List.ofFn f) (List.ofFn g) ↔
      ∀ a b : Fin k, (f a < f b ↔ g a < g b) := by
  constructor
  · intro h a b
    obtain ⟨hlen, hmain⟩ := h
    have hk : (List.ofFn g).length = k := List.length_ofFn
    have ha : (a.val) < (List.ofFn g).length := by simp [hk, a.isLt]
    have hb : (b.val) < (List.ofFn g).length := by simp [hk, b.isLt]
    have hiff := hmain a.val ha b.val hb
    rw [ofFn_getD_eq f a.val a.isLt, ofFn_getD_eq f b.val b.isLt,
      ofFn_getD_eq g a.val a.isLt, ofFn_getD_eq g b.val b.isLt] at hiff
    have ea : (⟨a.val, a.isLt⟩ : Fin k) = a := Fin.eta _ _
    have eb : (⟨b.val, b.isLt⟩ : Fin k) = b := Fin.eta _ _
    rw [ea, eb] at hiff
    exact hiff
  · intro h
    constructor
    · simp [List.length_ofFn]
    · intro i hi j hj
      have hk : (List.ofFn g).length = k := List.length_ofFn
      rw [hk] at hi hj
      rw [ofFn_getD_eq _ i hi, ofFn_getD_eq _ j hj, ofFn_getD_eq _ i hi,
        ofFn_getD_eq _ j hj]
      exact h ⟨i, hi⟩ ⟨j, hj⟩

private theorem containsPatternSeq_ofFn_iff {k : ℕ} (f g : Fin k → ℕ) :
    ContainsPatternSeq (List.ofFn f) (List.ofFn g) ↔
      SameRelativeOrder (List.ofFn f) (List.ofFn g) := by
  constructor
  · intro h
    obtain ⟨s, hmem, hrel⟩ := h
    have hsub : s.Sublist (List.ofFn f) := List.mem_sublists.mp hmem
    have hlen : s.length = (List.ofFn f).length := by
      have h1 : s.length = (List.ofFn g).length := hrel.1
      have h2 : (List.ofFn f).length = (List.ofFn g).length := by simp [List.length_ofFn]
      omega
    have heq : s = List.ofFn f := hsub.length_eq.mp hlen
    rw [heq] at hrel
    exact hrel
  · intro h
    have hmem : (List.ofFn f) ∈ (List.ofFn f).sublists :=
      List.mem_sublists.mpr (List.Sublist.refl _)
    exact ⟨List.ofFn f, hmem, h⟩

-- combined: containment pattern condition in terms of column order
private theorem containsPermutationMatrix_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (π : Equiv.Perm (Fin k)) :
    ContainsPermutationMatrix A π ↔
      ∃ r c : Fin k → Fin n, StrictMono r ∧ (∀ i, A (r i) (c i) = true) ∧
        ∀ a b : Fin k, ((c a).val < (c b).val ↔ (π a).val < (π b).val) := by
  unfold ContainsPermutationMatrix
  constructor
  · intro h
    obtain ⟨r, c, hr, hone, hpat⟩ := h
    have hrel := (containsPatternSeq_ofFn_iff _ _).mp hpat
    have hord := (sameRelativeOrder_ofFn_iff _ _).mp hrel
    exact ⟨r, c, hr, hone, hord⟩
  · intro h
    obtain ⟨r, c, hr, hone, hord⟩ := h
    have hrel := (sameRelativeOrder_ofFn_iff _ _).mpr hord
    have hpat := (containsPatternSeq_ofFn_iff _ _).mpr hrel
    exact ⟨r, c, hr, hone, hpat⟩

-- permutation values are injective
private theorem perm_val_injective {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Function.Injective fun i : Fin k => (π i).val := by
  intro a b hab
  have h1 : π a = π b := Fin.ext hab
  have h2 : a = b := π.injective h1
  exact h2

-- columns in a containment witness are injective
private theorem witness_col_injective {k : ℕ} (c : Fin k → ℕ) (g : Fin k → ℕ)
    (hg : Function.Injective g)
    (hord : ∀ a b : Fin k, (c a < c b ↔ g a < g b)) :
    Function.Injective c := by
  intro a b hab
  by_contra hne
  have hne' : g a ≠ g b := fun heq => hne (hg heq)
  rcases lt_trichotomy (g a) (g b) with hlt | heq | hgt
  · have := (hord a b).mpr hlt
    omega
  · exact hne' heq
  · have := (hord b a).mpr hgt
    omega

-- trivial counting bound: ones ≤ n * n
private theorem oneCount_le_sq (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool) :
    binaryMatrixOneCount A ≤ n * n := by
  unfold binaryMatrixOneCount
  have h1 : ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij => A ij.1 ij.2 = true).card ≤
      (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
  have h2 : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
    simp [Fintype.card_prod, Fintype.card_fin]
  omega

-- k = 0: every matrix contains the empty pattern
private theorem contains_empty (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool)
    (π : Equiv.Perm (Fin 0)) : ContainsPermutationMatrix A π := by
  rw [containsPermutationMatrix_iff]
  refine ⟨fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0, ?_⟩
  · intro a b _
    exact a.elim0
  · intro a b
    exact a.elim0

-- k = 1: any one gives containment; avoiding matrices are all-zero
private theorem contains_of_one {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (π : Equiv.Perm (Fin 1)) (i0 j0 : Fin n) (h : A i0 j0 = true) :
    ContainsPermutationMatrix A π := by
  rw [containsPermutationMatrix_iff]
  refine ⟨fun _ => i0, fun _ => j0, ?_, ?_, ?_⟩
  · intro a b hab
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    rw [ha, hb] at hab
    exact absurd hab (lt_irrefl _)
  · intro i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    exact h
  · intro a b
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    subst ha; subst hb
    simp

private theorem avoids_one_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (π : Equiv.Perm (Fin 1)) (h : ¬ ContainsPermutationMatrix A π) :
    binaryMatrixOneCount A = 0 := by
  unfold binaryMatrixOneCount
  have hempty :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij => A ij.1 ij.2 = true) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact h (contains_of_one A π ij.1 ij.2 hij)
  rw [hempty]
  rfl

-- fiber of division has size ≤ m
private theorem fiber_card_le {n m I : ℕ} (hm : 0 < m) :
    ((Finset.univ : Finset (Fin n)).filter fun i => i.val / m = I).card ≤ m := by
  have h1 : ((Finset.univ : Finset (Fin n)).filter fun i => i.val / m = I).card ≤
      (Finset.univ : Finset (Fin m)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin n => (⟨i.val % m, Nat.mod_lt _ hm⟩ : Fin m))
    · intro x _
      simp
    · intro x hx y hy hxy
      have hxdiv : x.val / m = I := by simpa using hx
      have hydiv : y.val / m = I := by simpa using hy
      have hxmod : x.val % m = y.val % m := by simpa using hxy
      have hxeq : m * (x.val / m) + x.val % m = x.val := Nat.div_add_mod _ _
      have hyeq : m * (y.val / m) + y.val % m = y.val := Nat.div_add_mod _ _
      rw [hxdiv] at hxeq
      rw [hydiv] at hyeq
      rw [hxmod] at hxeq
      have hval : x.val = y.val := hxeq.symm.trans hyeq
      exact Fin.ext hval
  simpa using h1

-- main induction for k ≥ 2: block contraction with m = 2 * k ^ 2
private theorem linear_bound_aux {k : ℕ} (hk : 2 ≤ k) (π : Equiv.Perm (Fin k)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool),
      ¬ ContainsPermutationMatrix A π → binaryMatrixOneCount A ≤ C * n := by
  let m := 2 * k ^ 2
  have hkpos : 0 < k := by omega
  have hpow_pos : 0 < k ^ 2 := Nat.pow_pos hkpos
  have hm_pos : 0 < m := by simp [m, Nat.mul_pos (by decide : 0 < 2) hpow_pos]
  have hm_ge2 : 2 ≤ m := by
    have h1 : 4 ≤ k ^ 2 := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    simp [m]
    omega
  let C := 4 * (k - 1) * 2 ^ m * m ^ 2 + m + 1
  have hC_pos : 0 < C := by simp [C]
  have hC_ge_m : m ≤ C := by simp [C]; omega
  refine ⟨C, hC_pos, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hAv
    by_cases hn : n ≤ m
    · have h1 := oneCount_le_sq n A
      have h2 : n * n ≤ m * n := Nat.mul_le_mul_right n hn
      have h3 : m * n ≤ C * n := Nat.mul_le_mul_right n hC_ge_m
      omega
    · have hlt : m < n := not_le.mp hn
      let q := n / m + 1
      have hq_mul : q * m < 2 * n := by
        have h1 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
        simp [q, Nat.add_mul]
        omega
      have hq_lt : q < n := by
        have h2 : 2 * n ≤ m * n := Nat.mul_le_mul_right n hm_ge2
        have h3 : q * m < m * n := lt_of_lt_of_le hq_mul h2
        have h4 : q * m < n * m := by simpa [Nat.mul_comm] using h3
        exact Nat.lt_of_mul_lt_mul_right h4
      -- every index lies in some block
      have hmem : ∀ i : Fin n, i.val / m < q := by
        intro i
        have hle : i.val / m ≤ n / m := by
          apply Nat.div_le_div_right
          exact Nat.le_of_lt i.isLt
        simpa [q] using Nat.lt_succ_of_le hle
      -- block ones as a finset
      let blockOnes : Fin q → Fin q → Finset (Fin n × Fin n) :=
        fun I J => Finset.univ.filter
          (fun ij => ij.1.val / m = I.val ∧ ij.2.val / m = J.val ∧ A ij.1 ij.2 = true)
      -- contracted matrix: true iff block nonempty
      let M' : Matrix (Fin q) (Fin q) Bool :=
        fun I J => decide (0 < (blockOnes I J).card)
      have hM'_eq : ∀ I J : Fin q, M' I J = true ↔ 0 < (blockOnes I J).card := by
        intro I J
        simp [M']
      -- M' avoids the pattern (else A would contain it)
      have hM'_av : ¬ ContainsPermutationMatrix M' π := by
        intro hCon
        apply hAv
        rw [containsPermutationMatrix_iff] at hCon ⊢
        obtain ⟨r', c', hr', hone', hord'⟩ := hCon
        have hex : ∀ t : Fin k, ∃ i j : Fin n,
            i.val / m = (r' t).val ∧ j.val / m = (c' t).val ∧ A i j = true := by
          intro t
          have htrue : M' (r' t) (c' t) = true := hone' t
          have hpos : 0 < (blockOnes (r' t) (c' t)).card := (hM'_eq _ _).mp htrue
          have hne : (blockOnes (r' t) (c' t)).Nonempty := Finset.card_pos.mp hpos
          obtain ⟨ij, hij⟩ := hne
          exact ⟨ij.1, ij.2, (Finset.mem_filter.mp hij).2⟩
        choose r c hr using hex
        have hr'_inj : Function.Injective fun t : Fin k => ((c' t).val : ℕ) := by
          apply witness_col_injective _ _ (perm_val_injective π) hord'
        refine ⟨r, c, ?_, ?_, ?_⟩
        · intro a b hab
          have h1 : r' a < r' b := hr' hab
          have h2 : (r' a).val < (r' b).val := by simpa using h1
          have h3 : (r a).val < (r b).val :=
            Nat.lt_of_div_lt_div (by rw [(hr a).1, (hr b).1]; exact h2)
          simpa using h3
        · intro t
          exact (hr t).2.2
        · intro a b
          have h1 : ((c a).val < (c b).val ↔ (c' a).val < (c' b).val) := by
            by_cases heq : a = b
            · subst heq
              simp
            · have hne : (c' a).val ≠ (c' b).val := hr'_inj.ne heq
              constructor
              · intro hlt
                rcases lt_or_gt_of_ne hne with h' | h'
                · exact h'
                · have hrev : (c b).val < (c a).val :=
                    Nat.lt_of_div_lt_div (by rw [(hr b).2.1, (hr a).2.1]; exact h')
                  have : (c a).val < (c a).val := lt_trans hlt hrev
                  exact absurd this (lt_irrefl _)
              · intro hlt
                exact Nat.lt_of_div_lt_div (by rw [(hr a).2.1, (hr b).2.1]; exact hlt)
          exact Iff.trans h1 (hord' a b)
      -- rows and columns occupied in each block
      let rowsOf : Fin q → Fin q → Finset (Fin n) :=
        fun I J => (blockOnes I J).image Prod.fst
      let colsOf : Fin q → Fin q → Finset (Fin n) :=
        fun I J => (blockOnes I J).image Prod.snd
      -- row and column fibers
      let fiberR : Fin q → Finset (Fin n) :=
        fun I => Finset.univ.filter fun i => i.val / m = I.val
      let fiberC : Fin q → Finset (Fin n) :=
        fun J => Finset.univ.filter fun j => j.val / m = J.val
      have hrows_sub : ∀ I J, rowsOf I J ⊆ fiberR I := by
        intro I J x hx
        simp only [rowsOf, Finset.mem_image] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        simp only [fiberR, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem := (Finset.mem_filter.mp hp).2
        exact hmem.1
      have hcols_sub : ∀ I J, colsOf I J ⊆ fiberC J := by
        intro I J x hx
        simp only [colsOf, Finset.mem_image] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        simp only [fiberC, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem := (Finset.mem_filter.mp hp).2
        exact hmem.2.1
      have hfibR_le : ∀ I : Fin q, (fiberR I).card ≤ m := by
        intro I
        have h1 := fiber_card_le (n := n) (m := m) (I := I.val) hm_pos
        simpa [fiberR] using h1
      have hfibC_le : ∀ J : Fin q, (fiberC J).card ≤ m := by
        intro J
        have h1 := fiber_card_le (n := n) (m := m) (I := J.val) hm_pos
        simpa [fiberC] using h1
      -- per-block bound via rows × cols
      have hblock_le : ∀ I J, (blockOnes I J).card ≤
          (rowsOf I J).card * (colsOf I J).card := by
        intro I J
        simpa [rowsOf, colsOf] using
          (Finset.card_le_card (Finset.subset_product (s := blockOnes I J))).trans_eq
            (Finset.card_product _ _)
      -- tall blocks per row are few (else pattern appears)
      have htall_embed : ∀ (I : Fin q) (S : Finset (Fin n)) (Js : Finset (Fin q)),
          k ≤ S.card → k ≤ Js.card →
          (∀ J ∈ Js, rowsOf I J = S) → ContainsPermutationMatrix A π := by
        intro I S Js hSk hJk hEq
        -- pick k rows from S and k blocks from Js, increasingly
        obtain ⟨St, hStsub, hStcard⟩ := Finset.exists_subset_card_eq hSk
        obtain ⟨Jt, hJtsub, hJtcard⟩ := Finset.exists_subset_card_eq hJk
        let eS := St.orderEmbOfFin hStcard
        let eJ := Jt.orderEmbOfFin hJtcard
        have hr_mono : StrictMono (⇑eS : Fin k → Fin n) := eS.strictMono
        have hJ_mono : StrictMono (⇑eJ : Fin k → Fin q) := eJ.strictMono
        have hr_mem : ∀ i : Fin k, eS i ∈ S := fun i =>
          hStsub (St.orderEmbOfFin_mem hStcard i)
        have hJ_mem : ∀ j : Fin k, eJ j ∈ Js := fun j =>
          hJtsub (Jt.orderEmbOfFin_mem hJtcard j)
        -- for each pattern row, pick a column in the corresponding block
        have hex : ∀ i : Fin k, ∃ j : Fin n,
            j.val / m = (eJ (π i)).val ∧ A (eS i) j = true := by
          intro i
          have hJi : eJ (π i) ∈ Js := hJ_mem (π i)
          have hrows : rowsOf I (eJ (π i)) = S := hEq _ hJi
          have hrS : eS i ∈ S := hr_mem i
          have hrRows : eS i ∈ rowsOf I (eJ (π i)) := by rw [hrows]; exact hrS
          simp only [rowsOf, Finset.mem_image] at hrRows
          obtain ⟨p, hp, hfst⟩ := hrRows
          have hmem := (Finset.mem_filter.mp hp).2
          exact ⟨p.2, hmem.2.1, by rw [←hfst]; exact hmem.2.2⟩
        choose c hc using hex
        rw [containsPermutationMatrix_iff]
        refine ⟨⇑eS, c, hr_mono, fun i => (hc i).2, ?_⟩
        -- columns follow π via block order
        have hJ_inj : Function.Injective (⇑eJ : Fin k → Fin q) := hJ_mono.injective
        have hcomp_inj : Function.Injective fun i : Fin k => eJ (π i) :=
          hJ_inj.comp π.injective
        intro a b
        by_cases heq : a = b
        · subst heq
          simp
        · have hneFin : eJ (π a) ≠ eJ (π b) := hcomp_inj.ne heq
          have hne : (eJ (π a)).val ≠ (eJ (π b)).val := fun heq2 => hneFin (Fin.ext heq2)
          have hJiff : (eJ (π a)).val < (eJ (π b)).val ↔ (π a).val < (π b).val :=
            hJ_mono.lt_iff_lt
          have hciff : (c a).val < (c b).val ↔ (eJ (π a)).val < (eJ (π b)).val := by
            constructor
            · intro hlt
              rcases lt_or_gt_of_ne hne with h' | h'
              · exact h'
              · have hrev : (c b).val < (c a).val :=
                  Nat.lt_of_div_lt_div (by rw [(hc b).1, (hc a).1]; exact h')
                have : (c a).val < (c a).val := lt_trans hlt hrev
                exact absurd this (lt_irrefl _)
            · intro hlt
              exact Nat.lt_of_div_lt_div (by rw [(hc a).1, (hc b).1]; exact hlt)
          exact Iff.trans hciff hJiff
      have htall_per_row : ∀ I : Fin q,
          ((Finset.univ : Finset (Fin q)).filter fun J => k ≤ (rowsOf I J).card).card ≤
            (k - 1) * 2 ^ m := by
        intro I
        by_contra hgt
        push Not at hgt
        -- pigeonhole on row-sets
        let s := (Finset.univ : Finset (Fin q)).filter fun J => k ≤ (rowsOf I J).card
        let t := (fiberR I).powerset
        have hmap :
            Set.MapsTo (fun J => rowsOf I J) (↑s : Set (Fin q)) (↑t : Set (Finset (Fin n))) := by
          intro J hJ
          simp only [s, Finset.mem_coe, Finset.mem_filter] at hJ
          simp only [t, Finset.mem_coe, Finset.mem_powerset]
          exact hrows_sub I J
        have hpow : t.card ≤ 2 ^ m := by
          have h1 : t.card = 2 ^ (fiberR I).card := Finset.card_powerset _
          have h2 : (fiberR I).card ≤ m := hfibR_le I
          have h3 : 2 ^ (fiberR I).card ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) h2
          rw [h1]
          exact h3
        have hgt' : (k - 1) * 2 ^ m < s.card := hgt
        have hcard : (k - 1) * t.card < s.card := by
          have h4 : (k - 1) * t.card ≤ (k - 1) * 2 ^ m :=
            Nat.mul_le_mul_left _ hpow
          exact lt_of_le_of_lt h4 hgt'
        have hcard' : t.card * (k - 1) < s.card := by
          rw [Nat.mul_comm]
          exact hcard
        obtain ⟨S, -, hlt⟩ :=
          Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := s) (t := t)
            (f := fun J => rowsOf I J) (n := k - 1) (fun a ha => hmap ha) hcard'
        have hge : k ≤ (s.filter fun J => rowsOf I J = S).card := by omega
        -- fiber has ≥ k blocks sharing S; S has ≥ k rows
        let Js := s.filter fun J => rowsOf I J = S
        have hJk : k ≤ Js.card := hge
        have hSk : k ≤ S.card := by
          have hne : Js.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨J0, hJ0⟩ := hne
          have hmem := Finset.mem_filter.mp hJ0
          have hTall : k ≤ (rowsOf I J0).card := (Finset.mem_filter.mp hmem.1).2
          rw [hmem.2] at hTall
          exact hTall
        have hEq : ∀ J ∈ Js, rowsOf I J = S := by
          intro J hJ
          exact (Finset.mem_filter.mp hJ).2
        exact hAv (htall_embed I S Js hSk hJk hEq)
      -- wide blocks per column are few (symmetric)
      have hwide_embed : ∀ (J : Fin q) (S : Finset (Fin n)) (Is : Finset (Fin q)),
          k ≤ S.card → k ≤ Is.card →
          (∀ I ∈ Is, colsOf I J = S) → ContainsPermutationMatrix A π := by
        intro J S Is hSk hIk hEq
        -- pick k cols from S and k block-rows from Is, increasingly
        obtain ⟨St, hStsub, hStcard⟩ := Finset.exists_subset_card_eq hSk
        obtain ⟨It, hItsub, hItcard⟩ := Finset.exists_subset_card_eq hIk
        let eC := St.orderEmbOfFin hStcard
        let eR := It.orderEmbOfFin hItcard
        have hC_mono : StrictMono (⇑eC : Fin k → Fin n) := eC.strictMono
        have hR_mono : StrictMono (⇑eR : Fin k → Fin q) := eR.strictMono
        have hC_mem : ∀ j : Fin k, eC j ∈ S := fun j =>
          hStsub (St.orderEmbOfFin_mem hStcard j)
        have hR_mem : ∀ i : Fin k, eR i ∈ Is := fun i =>
          hItsub (It.orderEmbOfFin_mem hItcard i)
        -- for each pattern row, pick a row in the corresponding block
        have hex : ∀ i : Fin k, ∃ r : Fin n,
            r.val / m = (eR i).val ∧ A r (eC (π i)) = true := by
          intro i
          have hIi : eR i ∈ Is := hR_mem i
          have hcols : colsOf (eR i) J = S := hEq _ hIi
          have hcS : eC (π i) ∈ S := hC_mem (π i)
          have hcCols : eC (π i) ∈ colsOf (eR i) J := by rw [hcols]; exact hcS
          simp only [colsOf, Finset.mem_image] at hcCols
          obtain ⟨p, hp, hsnd⟩ := hcCols
          have hmem := (Finset.mem_filter.mp hp).2
          exact ⟨p.1, hmem.1, by rw [←hsnd]; exact hmem.2.2⟩
        choose r hr using hex
        rw [containsPermutationMatrix_iff]
        refine ⟨r, fun i => eC (π i), ?_, fun i => (hr i).2, ?_⟩
        · intro a b hab
          have h1 : eR a < eR b := hR_mono hab
          have h2 : (eR a).val < (eR b).val := by simpa using h1
          have h3 : (r a).val < (r b).val :=
            Nat.lt_of_div_lt_div (by rw [(hr a).1, (hr b).1]; exact h2)
          simpa using h3
        · intro a b
          exact hC_mono.lt_iff_lt
      have hwide_per_col : ∀ J : Fin q,
          ((Finset.univ : Finset (Fin q)).filter fun I => k ≤ (colsOf I J).card).card ≤
            (k - 1) * 2 ^ m := by
        intro J
        by_contra hgt
        push Not at hgt
        let s := (Finset.univ : Finset (Fin q)).filter fun I => k ≤ (colsOf I J).card
        let t := (fiberC J).powerset
        have hmap :
            Set.MapsTo (fun I => colsOf I J) (↑s : Set (Fin q)) (↑t : Set (Finset (Fin n))) := by
          intro I hI
          simp only [s, Finset.mem_coe, Finset.mem_filter] at hI
          simp only [t, Finset.mem_coe, Finset.mem_powerset]
          exact hcols_sub I J
        have hpow : t.card ≤ 2 ^ m := by
          have h1 : t.card = 2 ^ (fiberC J).card := Finset.card_powerset _
          have h2 : (fiberC J).card ≤ m := hfibC_le J
          have h3 : 2 ^ (fiberC J).card ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) h2
          rw [h1]
          exact h3
        have hgt' : (k - 1) * 2 ^ m < s.card := hgt
        have hcard : (k - 1) * t.card < s.card := by
          have h4 : (k - 1) * t.card ≤ (k - 1) * 2 ^ m :=
            Nat.mul_le_mul_left _ hpow
          exact lt_of_le_of_lt h4 hgt'
        have hcard' : t.card * (k - 1) < s.card := by
          rw [Nat.mul_comm]
          exact hcard
        obtain ⟨S, -, hlt⟩ :=
          Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := s) (t := t)
            (f := fun I => colsOf I J) (n := k - 1) (fun a ha => hmap ha) hcard'
        have hge : k ≤ (s.filter fun I => colsOf I J = S).card := by omega
        let Is := s.filter fun I => colsOf I J = S
        have hIk : k ≤ Is.card := hge
        have hSk : k ≤ S.card := by
          have hne : Is.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨I0, hI0⟩ := hne
          have hmem := Finset.mem_filter.mp hI0
          have hWide : k ≤ (colsOf I0 J).card := (Finset.mem_filter.mp hmem.1).2
          rw [hmem.2] at hWide
          exact hWide
        have hEq : ∀ I ∈ Is, colsOf I J = S := by
          intro I hI
          exact (Finset.mem_filter.mp hI).2
        exact hAv (hwide_embed J S Is hSk hIk hEq)
      -- total tall blocks ≤ q * (k-1) * 2^m
      have htall_total :
          ((Finset.univ : Finset (Fin q × Fin q)).filter
            fun IJ => k ≤ (rowsOf IJ.1 IJ.2).card).card ≤ q * ((k - 1) * 2 ^ m) := by
        by_contra hgt
        push Not at hgt
        let TallSet := (Finset.univ : Finset (Fin q × Fin q)).filter
          fun IJ => k ≤ (rowsOf IJ.1 IJ.2).card
        have hgt' : q * ((k - 1) * 2 ^ m) < TallSet.card := hgt
        -- some row has many tall blocks
        have hcard : ((k - 1) * 2 ^ m) * (Finset.univ : Finset (Fin q)).card < TallSet.card := by
          have huniv : (Finset.univ : Finset (Fin q)).card = q := by simp
          rw [huniv]
          have hcomm : q * ((k - 1) * 2 ^ m) = ((k - 1) * 2 ^ m) * q := Nat.mul_comm _ _
          omega
        -- some block-row holds more tall blocks than the per-row bound
        have hcard' : (Finset.univ : Finset (Fin q)).card * ((k - 1) * 2 ^ m) <
            TallSet.card := by
          rw [Nat.mul_comm]
          exact hcard
        obtain ⟨I, -, hge⟩ :=
          Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := TallSet)
            (t := Finset.univ) (f := Prod.fst) (n := (k - 1) * 2 ^ m)
            (fun a _ => Finset.mem_univ a.1) hcard'
        -- fiber corresponds to tall blocks in row I
        have hEq : (TallSet.filter fun IJ => IJ.1 = I).card =
            ((Finset.univ : Finset (Fin q)).filter fun J => k ≤ (rowsOf I J).card).card := by
          have hinj : Function.Injective fun J : Fin q => (I, J) := by
            intro a b hab
            simpa using hab
          have himg : TallSet.filter (fun IJ : Fin q × Fin q => IJ.1 = I) =
              ((Finset.univ : Finset (Fin q)).filter fun J => k ≤ (rowsOf I J).card).image
                fun J => (I, J) := by
            apply Finset.ext
            intro X
            simp only [TallSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro h
              obtain ⟨hTall, hEq⟩ := h
              have hTall' : k ≤ (rowsOf I X.2).card := by simpa [hEq] using hTall
              have hEq' : (I, X.2) = X := by simp [←hEq, Prod.mk.eta]
              exact ⟨X.2, hTall', hEq'⟩
            · intro h
              obtain ⟨J, hTall, hEq⟩ := h
              have h1 : X.1 = I := by simpa using congrArg Prod.fst hEq.symm
              have h2 : k ≤ (rowsOf X.1 X.2).card := by
                have h3 : X.2 = J := by simpa using congrArg Prod.snd hEq.symm
                simpa [h1, h3] using hTall
              exact ⟨h2, h1⟩
          rw [himg]
          exact Finset.card_image_of_injective _ hinj
        have hle := htall_per_row I
        omega
      -- total wide blocks ≤ q * (k-1) * 2^m (symmetric)
      have hwide_total :
          ((Finset.univ : Finset (Fin q × Fin q)).filter
            fun IJ => k ≤ (colsOf IJ.1 IJ.2).card).card ≤ q * ((k - 1) * 2 ^ m) := by
        by_contra hgt
        push Not at hgt
        let WideSet := (Finset.univ : Finset (Fin q × Fin q)).filter
          fun IJ => k ≤ (colsOf IJ.1 IJ.2).card
        have hgt' : q * ((k - 1) * 2 ^ m) < WideSet.card := hgt
        have hcard : ((k - 1) * 2 ^ m) * (Finset.univ : Finset (Fin q)).card < WideSet.card := by
          have huniv : (Finset.univ : Finset (Fin q)).card = q := by simp
          rw [huniv]
          have hcomm : q * ((k - 1) * 2 ^ m) = ((k - 1) * 2 ^ m) * q := Nat.mul_comm _ _
          omega
        -- some block-column holds more wide blocks than the per-column bound
        have hcard' : (Finset.univ : Finset (Fin q)).card * ((k - 1) * 2 ^ m) <
            WideSet.card := by
          rw [Nat.mul_comm]
          exact hcard
        obtain ⟨J, -, hge⟩ :=
          Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := WideSet)
            (t := Finset.univ) (f := Prod.snd) (n := (k - 1) * 2 ^ m)
            (fun a _ => Finset.mem_univ a.2) hcard'
        have hEq : (WideSet.filter fun IJ => IJ.2 = J).card =
            ((Finset.univ : Finset (Fin q)).filter fun I => k ≤ (colsOf I J).card).card := by
          have hinj : Function.Injective fun I : Fin q => (I, J) := by
            intro a b hab
            simpa using hab
          have himg : WideSet.filter (fun IJ : Fin q × Fin q => IJ.2 = J) =
              ((Finset.univ : Finset (Fin q)).filter fun I => k ≤ (colsOf I J).card).image
                fun I => (I, J) := by
            apply Finset.ext
            intro X
            simp only [WideSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro h
              obtain ⟨hWide, hEq⟩ := h
              have hWide' : k ≤ (colsOf X.1 J).card := by simpa [hEq] using hWide
              have hEq' : (X.1, J) = X := by simp [←hEq, Prod.mk.eta]
              exact ⟨X.1, hWide', hEq'⟩
            · intro h
              obtain ⟨I, hWide, hEq⟩ := h
              have h1 : X.2 = J := by simpa using congrArg Prod.snd hEq.symm
              have h2 : k ≤ (colsOf X.1 X.2).card := by
                have h3 : X.1 = I := by simpa using congrArg Prod.fst hEq.symm
                simpa [h3, h1] using hWide
              exact ⟨h2, h1⟩
          rw [himg]
          exact Finset.card_image_of_injective _ hinj
        have hle := hwide_per_col J
        omega
      -- every block has ≤ m^2 ones
      have hblock_le_m2 : ∀ I J, (blockOnes I J).card ≤ m ^ 2 := by
        intro I J
        have h1 := hblock_le I J
        have hr : (rowsOf I J).card ≤ m :=
          le_trans (Finset.card_le_card (hrows_sub I J)) (hfibR_le I)
        have hc : (colsOf I J).card ≤ m :=
          le_trans (Finset.card_le_card (hcols_sub I J)) (hfibC_le J)
        have h2 : (rowsOf I J).card * (colsOf I J).card ≤ m * m :=
          Nat.mul_le_mul hr hc
        have h3 : m ^ 2 = m * m := pow_two _
        omega
      -- neither tall nor wide blocks have ≤ (k-1)^2 ones
      have hblock_le_neither : ∀ I J, ¬ k ≤ (rowsOf I J).card → ¬ k ≤ (colsOf I J).card →
          (blockOnes I J).card ≤ (k - 1) ^ 2 := by
        intro I J hr hc
        have h1 := hblock_le I J
        have hr' : (rowsOf I J).card < k := not_le.mp hr
        have hc' : (colsOf I J).card < k := not_le.mp hc
        have hr2 : (rowsOf I J).card ≤ k - 1 := by omega
        have hc2 : (colsOf I J).card ≤ k - 1 := by omega
        have h2 : (rowsOf I J).card * (colsOf I J).card ≤ (k - 1) * (k - 1) :=
          Nat.mul_le_mul hr2 hc2
        have h3 : (k - 1) ^ 2 = (k - 1) * (k - 1) := pow_two _
        omega
      -- total ones = sum over blocks
      have hcount_eq : binaryMatrixOneCount A =
          ∑ IJ ∈ (Finset.univ : Finset (Fin q × Fin q)), (blockOnes IJ.1 IJ.2).card := by
        -- map each one to its block
        let f : Fin n × Fin n → Fin q × Fin q :=
          fun ij => (⟨ij.1.val / m, hmem ij.1⟩, ⟨ij.2.val / m, hmem ij.2⟩)
        let s := (Finset.univ : Finset (Fin n × Fin n)).filter fun ij => A ij.1 ij.2 = true
        have hs : binaryMatrixOneCount A = s.card := rfl
        rw [hs]
        have hmap : Set.MapsTo f (↑s : Set (Fin n × Fin n))
            (↑(Finset.univ : Finset (Fin q × Fin q)) : Set (Fin q × Fin q)) := by
          intro x hx
          simp
        have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := s)
          (t := Finset.univ) hmap
        rw [hsum]
        apply Finset.sum_congr rfl
        intro IJ hIJ
        -- fiber = blockOnes
        have hfib : (s.filter fun a => f a = IJ) = blockOnes IJ.1 IJ.2 := by
          apply Finset.ext
          intro X
          simp only [s, f, blockOnes, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            obtain ⟨hA, hEq⟩ := h
            have h1 : X.1.val / m = IJ.1.val := by
              have h2 := congrArg Prod.fst hEq
              have h3 := congrArg Fin.val h2
              simpa using h3
            have h2 : X.2.val / m = IJ.2.val := by
              have h3 := congrArg Prod.snd hEq
              have h4 := congrArg Fin.val h3
              simpa using h4
            exact ⟨h1, h2, hA⟩
          · intro h
            obtain ⟨h1, h2, hA⟩ := h
            constructor
            · exact hA
            · have e1 : (⟨X.1.val / m, hmem X.1⟩ : Fin q) = IJ.1 := Fin.ext h1
              have e2 : (⟨X.2.val / m, hmem X.2⟩ : Fin q) = IJ.2 := Fin.ext h2
              exact Prod.ext e1 e2
        rw [hfib]
      -- apply IH to M'
      have hIH : binaryMatrixOneCount M' ≤ C * q := ih q hq_lt M' hM'_av
      -- nonempty blocks = ones of M'
      have hNonempty_eq : ((Finset.univ : Finset (Fin q × Fin q)).filter
          fun IJ => 0 < (blockOnes IJ.1 IJ.2).card).card = binaryMatrixOneCount M' := by
        have hEq : ((Finset.univ : Finset (Fin q × Fin q)).filter
            fun IJ => 0 < (blockOnes IJ.1 IJ.2).card) =
            ((Finset.univ : Finset (Fin q × Fin q)).filter
              fun IJ => M' IJ.1 IJ.2 = true) := by
          apply Finset.ext
          intro X
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hM'_eq X.1 X.2).symm
        rw [hEq]
        rfl
      -- split sum into tall / wide / neither
      let TallP : Fin q × Fin q → Prop := fun IJ => k ≤ (rowsOf IJ.1 IJ.2).card
      let WideP : Fin q × Fin q → Prop := fun IJ => k ≤ (colsOf IJ.1 IJ.2).card
      let NonemptyP : Fin q × Fin q → Prop := fun IJ => 0 < (blockOnes IJ.1 IJ.2).card
      have hsum_split1 :
          (∑ IJ ∈ (Finset.univ : Finset (Fin q × Fin q)), (blockOnes IJ.1 IJ.2).card) =
          (∑ IJ ∈ (Finset.univ : Finset (Fin q × Fin q)).filter TallP, (blockOnes IJ.1 IJ.2).card) +
          (∑ IJ ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun IJ => ¬ TallP IJ),
            (blockOnes IJ.1 IJ.2).card) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q × Fin q))
          TallP (fun IJ => (blockOnes IJ.1 IJ.2).card)).symm
      -- tall sum ≤ #tall * m^2
      have htall_sum_le : (∑ IJ ∈ (Finset.univ : Finset (Fin q × Fin q)).filter TallP,
          (blockOnes IJ.1 IJ.2).card) ≤
          ((Finset.univ : Finset (Fin q × Fin q)).filter TallP).card * m ^ 2 := by
        have h1 : ∀ IJ ∈ (Finset.univ : Finset (Fin q × Fin q)).filter TallP,
            (blockOnes IJ.1 IJ.2).card ≤ m ^ 2 := by
          intro IJ hIJ
          exact hblock_le_m2 IJ.1 IJ.2
        have h2 : (∑ IJ ∈ (Finset.univ : Finset (Fin q × Fin q)).filter TallP,
            (blockOnes IJ.1 IJ.2).card) ≤
            ∑ _IJ ∈ (Finset.univ : Finset (Fin q × Fin q)).filter TallP, m ^ 2 :=
          Finset.sum_le_sum h1
        have h3 : (∑ _IJ ∈ (Finset.univ : Finset (Fin q × Fin q)).filter TallP, m ^ 2) =
            ((Finset.univ : Finset (Fin q × Fin q)).filter TallP).card * m ^ 2 := by
          simp [Finset.sum_const]
        omega
      -- split nontall into wide / neither
      let NonTallSet := (Finset.univ : Finset (Fin q × Fin q)).filter fun IJ => ¬ TallP IJ
      have hsum_split2 : (∑ IJ ∈ NonTallSet, (blockOnes IJ.1 IJ.2).card) =
          (∑ IJ ∈ NonTallSet.filter WideP, (blockOnes IJ.1 IJ.2).card) +
          (∑ IJ ∈ NonTallSet.filter (fun IJ => ¬ WideP IJ), (blockOnes IJ.1 IJ.2).card) :=
        (Finset.sum_filter_add_sum_filter_not NonTallSet WideP
          (fun IJ => (blockOnes IJ.1 IJ.2).card)).symm
      -- wide-nontall sum ≤ #wide * m^2
      have hwideNontall_le : (∑ IJ ∈ NonTallSet.filter WideP, (blockOnes IJ.1 IJ.2).card) ≤
          ((Finset.univ : Finset (Fin q × Fin q)).filter WideP).card * m ^ 2 := by
        have h1 : ∀ IJ ∈ NonTallSet.filter WideP, (blockOnes IJ.1 IJ.2).card ≤ m ^ 2 := by
          intro IJ hIJ
          exact hblock_le_m2 IJ.1 IJ.2
        have h2 : (∑ IJ ∈ NonTallSet.filter WideP, (blockOnes IJ.1 IJ.2).card) ≤
            (NonTallSet.filter WideP).card * m ^ 2 := by
          have h3 : (∑ IJ ∈ NonTallSet.filter WideP, (blockOnes IJ.1 IJ.2).card) ≤
              ∑ _IJ ∈ NonTallSet.filter WideP, m ^ 2 := Finset.sum_le_sum h1
          have h4 : (∑ _IJ ∈ NonTallSet.filter WideP, m ^ 2) =
              (NonTallSet.filter WideP).card * m ^ 2 := by simp [Finset.sum_const]
          omega
        have hsub : NonTallSet.filter WideP ⊆
            (Finset.univ : Finset (Fin q × Fin q)).filter WideP := by
          intro X hX
          simp only [NonTallSet, Finset.mem_filter] at hX ⊢
          exact ⟨hX.1.1, hX.2⟩
        have hcard : (NonTallSet.filter WideP).card ≤
            ((Finset.univ : Finset (Fin q × Fin q)).filter WideP).card :=
          Finset.card_le_card hsub
        have hmul : (NonTallSet.filter WideP).card * m ^ 2 ≤
            ((Finset.univ : Finset (Fin q × Fin q)).filter WideP).card * m ^ 2 :=
          Nat.mul_le_mul_right _ hcard
        omega
      -- neither set split into nonempty / empty
      let NeitherSet := NonTallSet.filter fun IJ => ¬ WideP IJ
      have hsum_split3 : (∑ IJ ∈ NeitherSet, (blockOnes IJ.1 IJ.2).card) =
          (∑ IJ ∈ NeitherSet.filter NonemptyP, (blockOnes IJ.1 IJ.2).card) +
          (∑ IJ ∈ NeitherSet.filter (fun IJ => ¬ NonemptyP IJ), (blockOnes IJ.1 IJ.2).card) :=
        (Finset.sum_filter_add_sum_filter_not NeitherSet NonemptyP
          (fun IJ => (blockOnes IJ.1 IJ.2).card)).symm
      have hempty_sum : (∑ IJ ∈ NeitherSet.filter (fun IJ => ¬ NonemptyP IJ),
          (blockOnes IJ.1 IJ.2).card) = 0 := by
        apply Finset.sum_eq_zero
        intro IJ hIJ
        have hmem := Finset.mem_filter.mp hIJ
        have hneg : ¬ 0 < (blockOnes IJ.1 IJ.2).card := hmem.2
        omega
      -- neither-nonempty sum ≤ #nonempty * (k-1)^2
      have hneither_le : (∑ IJ ∈ NeitherSet.filter NonemptyP, (blockOnes IJ.1 IJ.2).card) ≤
          ((Finset.univ : Finset (Fin q × Fin q)).filter NonemptyP).card * (k - 1) ^ 2 := by
        have h1 : ∀ IJ ∈ NeitherSet.filter NonemptyP, (blockOnes IJ.1 IJ.2).card ≤ (k - 1) ^ 2 := by
          intro IJ hIJ
          have hmem := Finset.mem_filter.mp hIJ
          have hNei := hmem.1
          simp only [NeitherSet, NonTallSet, Finset.mem_filter] at hNei
          have hTall : ¬ TallP IJ := hNei.1.2
          have hWide : ¬ WideP IJ := hNei.2
          simp only [TallP, WideP] at hTall hWide
          exact hblock_le_neither IJ.1 IJ.2 hTall hWide
        have h2 : (∑ IJ ∈ NeitherSet.filter NonemptyP, (blockOnes IJ.1 IJ.2).card) ≤
            (NeitherSet.filter NonemptyP).card * (k - 1) ^ 2 := by
          have h3 : (∑ IJ ∈ NeitherSet.filter NonemptyP, (blockOnes IJ.1 IJ.2).card) ≤
              ∑ _IJ ∈ NeitherSet.filter NonemptyP, (k - 1) ^ 2 := Finset.sum_le_sum h1
          have h4 : (∑ _IJ ∈ NeitherSet.filter NonemptyP, (k - 1) ^ 2) =
              (NeitherSet.filter NonemptyP).card * (k - 1) ^ 2 := by simp [Finset.sum_const]
          omega
        have hsub : NeitherSet.filter NonemptyP ⊆
            (Finset.univ : Finset (Fin q × Fin q)).filter NonemptyP := by
          intro X hX
          simp only [NeitherSet, NonTallSet, Finset.mem_filter] at hX ⊢
          exact ⟨hX.1.1.1, hX.2⟩
        have hcard : (NeitherSet.filter NonemptyP).card ≤
            ((Finset.univ : Finset (Fin q × Fin q)).filter NonemptyP).card :=
          Finset.card_le_card hsub
        have hmul : (NeitherSet.filter NonemptyP).card * (k - 1) ^ 2 ≤
            ((Finset.univ : Finset (Fin q × Fin q)).filter NonemptyP).card * (k - 1) ^ 2 :=
          Nat.mul_le_mul_right _ hcard
        omega
      -- assemble total bound
      have hTallCard : ((Finset.univ : Finset (Fin q × Fin q)).filter TallP).card ≤
          q * ((k - 1) * 2 ^ m) := htall_total
      have hWideCard : ((Finset.univ : Finset (Fin q × Fin q)).filter WideP).card ≤
          q * ((k - 1) * 2 ^ m) := hwide_total
      have hNonemptyCard :
          ((Finset.univ : Finset (Fin q × Fin q)).filter NonemptyP).card ≤ C * q := by
        have hEq : ((Finset.univ : Finset (Fin q × Fin q)).filter NonemptyP).card =
            ((Finset.univ : Finset (Fin q × Fin q)).filter
              fun IJ => 0 < (blockOnes IJ.1 IJ.2).card).card := rfl
        rw [hEq, hNonempty_eq]
        exact hIH
      -- combine sums
      have htotal_le : binaryMatrixOneCount A ≤
          q * ((k - 1) * 2 ^ m) * m ^ 2 +
            (q * ((k - 1) * 2 ^ m) * m ^ 2 + C * q * (k - 1) ^ 2) := by
        have e1 : binaryMatrixOneCount A =
            (∑ IJ ∈ (Finset.univ : Finset (Fin q × Fin q)).filter TallP,
              (blockOnes IJ.1 IJ.2).card) +
            ((∑ IJ ∈ NonTallSet.filter WideP, (blockOnes IJ.1 IJ.2).card) +
              (∑ IJ ∈ NeitherSet.filter NonemptyP, (blockOnes IJ.1 IJ.2).card)) := by
          rw [hcount_eq, hsum_split1, hsum_split2, hsum_split3, hempty_sum, add_zero]
        rw [e1]
        have g1 : (∑ IJ ∈ (Finset.univ : Finset (Fin q × Fin q)).filter TallP,
            (blockOnes IJ.1 IJ.2).card) ≤ q * ((k - 1) * 2 ^ m) * m ^ 2 := by
          have a1 := htall_sum_le
          have a2 : ((Finset.univ : Finset (Fin q × Fin q)).filter TallP).card * m ^ 2 ≤
              q * ((k - 1) * 2 ^ m) * m ^ 2 := Nat.mul_le_mul_right _ hTallCard
          exact le_trans a1 a2
        have g2 : (∑ IJ ∈ NonTallSet.filter WideP, (blockOnes IJ.1 IJ.2).card) ≤
            q * ((k - 1) * 2 ^ m) * m ^ 2 := by
          have b1 := hwideNontall_le
          have b2 : ((Finset.univ : Finset (Fin q × Fin q)).filter WideP).card * m ^ 2 ≤
              q * ((k - 1) * 2 ^ m) * m ^ 2 := Nat.mul_le_mul_right _ hWideCard
          exact le_trans b1 b2
        have g3 : (∑ IJ ∈ NeitherSet.filter NonemptyP, (blockOnes IJ.1 IJ.2).card) ≤
            C * q * (k - 1) ^ 2 := by
          have c1 := hneither_le
          have c2 : ((Finset.univ : Finset (Fin q × Fin q)).filter NonemptyP).card * (k - 1) ^ 2 ≤
              C * q * (k - 1) ^ 2 := Nat.mul_le_mul_right _ hNonemptyCard
          exact le_trans c1 c2
        exact Nat.add_le_add g1 (Nat.add_le_add g2 g3)
      -- final arithmetic: bound ≤ C * n
      have hfinal : q * ((k - 1) * 2 ^ m) * m ^ 2 +
          (q * ((k - 1) * 2 ^ m) * m ^ 2 + C * q * (k - 1) ^ 2) ≤ C * n := by
        have h1 : k - 1 < k := by omega
        have hK_lt : (k - 1) ^ 2 < k ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
        have h2K_lt_m : 2 * (k - 1) ^ 2 < m := by
          have hm_eq : m = 2 * k ^ 2 := rfl
          rw [hm_eq]
          exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).mpr hK_lt
        have hC_ge : 4 * ((k - 1) * 2 ^ m) * m ^ 2 ≤ C := by
          have hEq : 4 * ((k - 1) * 2 ^ m) * m ^ 2 = 4 * (k - 1) * 2 ^ m * m ^ 2 := by
            rw [Nat.mul_assoc 4 (k - 1) (2 ^ m)]
          rw [hEq]
          simp [C, Nat.add_assoc]
        -- key: 2*K < m gives m - 2*K ≥ 1
        have hsub_ge : 1 ≤ m - 2 * (k - 1) ^ 2 := by
          have hle : 2 * (k - 1) ^ 2 + 1 ≤ m := Nat.succ_le_of_lt h2K_lt_m
          omega
        -- abbreviations for factoring
        set B := (k - 1) * 2 ^ m with hBdef
        set K := (k - 1) ^ 2 with hKdef
        set U := B * m ^ 2 with hUdef
        set V := C * K with hVdef
        set W := U + (U + V) with hWdef
        have hK_pos : 0 < K := by
          have hk1 : 0 < k - 1 := by omega
          simp [hKdef, Nat.pow_pos hk1]
        have hV_pos : 0 < V := Nat.mul_pos hC_pos hK_pos
        have hW_pos : 0 < W := by
          have h1 : V ≤ U + V := Nat.le_add_left _ _
          have h2 : U + V ≤ U + (U + V) := Nat.add_le_add_left h1 _
          have h3 : V ≤ W := le_trans h1 h2
          exact lt_of_lt_of_le hV_pos h3
        -- LHS = q * W
        have hLHS_eq : q * ((k - 1) * 2 ^ m) * m ^ 2 +
            (q * ((k - 1) * 2 ^ m) * m ^ 2 + C * q * (k - 1) ^ 2) = q * W := by
          simp only [hWdef, hUdef, hVdef, hBdef, hKdef]
          ring
        rw [hLHS_eq]
        -- suffices (q*W)*m ≤ (C*n)*m
        have hcancel : q * W ≤ C * n := by
          apply Nat.le_of_mul_le_mul_right (c := m) _ hm_pos
          have hlt1 : (q * m) * W < (2 * n) * W :=
            (Nat.mul_lt_mul_right hW_pos).mpr hq_mul
          have hle2 : (2 * n) * W ≤ (C * m) * n := by
            have h2W : 2 * W = 2 * C * K + 4 * B * m ^ 2 := by
              simp only [hWdef, hUdef, hVdef]
              ring
            have hCm : C * m = 2 * C * K + C * (m - 2 * K) := by
              have hle : 2 * K ≤ m := le_of_lt h2K_lt_m
              have hsplit : m = 2 * K + (m - 2 * K) := (Nat.add_sub_cancel' hle).symm
              have hmul : C * m = C * (2 * K) + C * (m - 2 * K) := by
                conv_lhs => rw [hsplit]
                exact Nat.mul_add _ _ _
              have hcomm : C * (2 * K) = 2 * C * K := by ring
              rw [hmul, hcomm]
            have hmain : 4 * B * m ^ 2 ≤ C * (m - 2 * K) := by
              have h1 : 4 * B * m ^ 2 * 1 ≤ C * (m - 2 * K) :=
                Nat.mul_le_mul hC_ge hsub_ge
              simpa using h1
            have h2W_le : 2 * W ≤ C * m := by
              rw [h2W, hCm]
              exact Nat.add_le_add_left hmain _
            have e3 : (2 * n) * W = n * (2 * W) := by ring
            have e4 : (C * m) * n = n * (C * m) := by ring
            rw [e3, e4]
            exact Nat.mul_le_mul_left n h2W_le
          have e1 : (q * W) * m = (q * m) * W := by ring
          have e2 : (C * n) * m = (C * m) * n := by ring
          rw [e1, e2]
          exact le_trans (le_of_lt hlt1) hle2
        exact hcancel
      exact le_trans htotal_le hfinal

/-- **Marcus–Tardos theorem (the Füredi–Hajnal conjecture for permutation matrices).**
For every `k × k` permutation matrix, represented by the permutation `π`, there is a
positive integer constant `C`, independent of `n` and `A`, such that every `n × n`
binary matrix avoiding that pattern has at most `C * n` ones. Containment deletes
rows and columns in their original order and requires ones only where the pattern
has ones. An integer constant suffices by rounding up a real constant. The empty
pattern is allowed: every matrix contains it, so its avoidance condition is false.

Source: Adam Marcus and Gábor Tardos, *Excluded Permutation Matrices and the
Stanley–Wilf Conjecture*, Journal of Combinatorial Theory, Series A 107(1)
(2004), 153–160, Theorem 1. -/
public theorem exists_linear_bound_of_avoidsPermutationMatrix (k : ℕ)
    (π : Equiv.Perm (Fin k)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool),
      ¬ ContainsPermutationMatrix A π → binaryMatrixOneCount A ≤ C * n := by
  match k, π with
  | 0, π0 =>
    refine ⟨1, by decide, fun n A hAv => ?_⟩
    exact absurd (contains_empty n A π0) hAv
  | 1, π1 =>
    refine ⟨1, by decide, fun n A hAv => ?_⟩
    have h0 := avoids_one_eq_zero A π1 hAv
    omega
  | k + 2, πk =>
    exact linear_bound_aux (by omega) πk

end MetaMathlibExt
