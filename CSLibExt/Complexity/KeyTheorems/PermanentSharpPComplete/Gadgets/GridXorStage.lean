/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridXorColumns

/-!
# Eliminating the exclusive-or gadgets of the grid
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

variable {R : Type*} [CommRing R]

theorem mem_litCells' {φ : CNF} {V : ℕ} {o : ℕ × ℕ} :
    o ∈ litCells φ V ↔ o.1 < φ.length ∧ o.2 < V ∧ (slotAt φ o.1 o.2).isSome := by
  simp [litCells, and_assoc]

theorem rowOf_val_of_lt {m i : ℕ} (h : i < m) : (rowOf m i : ℕ) = i + 1 := by
  simp [rowOf]
  omega

theorem colOf_val_of_lt {V j : ℕ} (h : j < V) : (colOf V j : ℕ) = j + 1 := by
  simp [colOf]
  omega

theorem ofNat_val {n j : ℕ} (h : j < n + 1) : (Fin.ofNat (n + 1) j : ℕ) = j := by
  simp
  omega

theorem cellSlot_succ_succ (φ : CNF) (i j : ℕ) : cellSlot φ (i + 1) (j + 1) = slotAt φ i j := by
  simp [cellSlot, slotAt]

theorem pathOff_some (b : Bool) : pathOff (some b) = if b then 1 else 2 := by
  cases b <;> rfl

-- The exclusive-or specification of a literal cell. Over a commutative ring in which
-- $2^k = 0$, for every literal cell `o` of `litCells φ V`, the matrix `gridInt φ φ.length V k`
-- satisfies `XorSpec` with gadget `xorG o` and ports `xorU o`, `xorV φ o`, `xorU' o` and
-- `xorV' φ o`: the four gadget vertices are distinct and differ from the ports,
-- `xorU o ≠ xorV φ o` and `xorU' o ≠ xorV' φ o`; the entries among the gadget vertices are those
-- of `xorGadget`; the only other nonzero entries out of the gadget are $1$ from gadget vertex $0$
-- to `xorV' φ o` and from gadget vertex $3$ to `xorU' o`; the only other nonzero entries into it
-- are $1$ from `xorU o` to gadget vertex $0$ and from `xorV φ o` to gadget vertex $3$; and the
-- entries from `xorU o` to `xorU' o` and from `xorV φ o` to `xorV' φ o` are $0$.
theorem gridInt_xorSpec (φ : CNF) (V k : ℕ) (h2 : (2 : R) ^ k = 0) (o : ℕ × ℕ)
    (ho : o ∈ litCells φ V) :
    XorSpec (gridInt φ φ.length V k : Matrix _ _ R) (xorG o) (xorU o) (xorV φ o) (xorU' o)
      (xorV' φ o) := by
  obtain ⟨h1, h2', hsome⟩ := mem_litCells'.1 ho
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome
  have hr : (rowOf φ.length o.1 : ℕ) = o.1 + 1 := rowOf_val_of_lt h1
  have hs : (colOf V o.2 : ℕ) = o.2 + 1 := colOf_val_of_lt h2'
  have hs0 : (Fin.ofNat (V + 1) o.2 : ℕ) = o.2 := ofNat_val (by omega)
  have hcs : cellSlot φ (rowOf φ.length o.1) (colOf V o.2) = some b := by
    rw [hr, hs, cellSlot_succ_succ, hb]
  have hv' : (xorV' φ o : Vtx φ.length V k) =
      (rowOf φ.length o.1, colOf V o.2, .inl (if b then 1 else 2)) := by
    simp [xorV', hb, pathOff_some]
  have hvdef : (xorV φ o : Vtx φ.length V k) = if o.1 = 0 then (0, colOf V o.2, .inl 0)
      else (Fin.ofNat (φ.length + 1) o.1, colOf V o.2, .inl (if b then 1 else 2)) := by
    simp [xorV, hb, pathOff_some]
  have hpath : ∀ c : Bool, ((if c then 1 else 2 : Fin 9) : ℕ) ≠ 0 ∧
      ((if c then 1 else 2 : Fin 9) : ℕ) < 3 := fun c => by cases c <;> simp
  refine
    { inj := fun a a' h => ?_
      hu := fun a h => ?_
      hv := fun a h => ?_
      hu' := fun a h => ?_
      hv' := fun a h => ?_
      huv := fun h => ?_
      huv' := fun h => ?_
      gad := cell_gad φ _ _ b hcs h2
      out := fun a j hj => ?_
      inn := fun i a hi => ?_
      uu := ?_
      vv := ?_ }
  · simp only [xorG, Prod.mk.injEq, Sum.inl.injEq, Fin.mk.injEq, true_and] at h
    exact Fin.ext (by omega)
  · simp [xorG, xorU] at h
  · rw [hvdef] at h
    have := hpath b
    split_ifs at h <;> simp only [xorG, Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff] at h <;> omega
  · simp [xorG, xorU'] at h
  · rw [hv'] at h
    simp only [xorG, Prod.mk.injEq, Sum.inl.injEq, true_and, Fin.ext_iff] at h
    have := hpath b
    omega
  · rw [hvdef] at h
    have := hpath b
    by_cases h0 : o.1 = 0
    · rw [ite_eq_left h0] at h
      simp only [xorU, Prod.mk.injEq, Fin.ext_iff, hr, Fin.val_zero] at h
      omega
    · rw [ite_eq_right h0] at h
      simp only [xorU, Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff] at h
      omega
  · rw [hv'] at h
    simp only [xorU', Prod.mk.injEq, Sum.inl.injEq, true_and, Fin.ext_iff] at h
    have := hpath b
    omega
  · rw [hv']
    exact cell_out φ _ _ b (by omega) (by omega) hcs a j hj
  · refine cell_inn φ _ _ b (by omega) (by omega) hcs _ (fun x => ?_) _ (fun x => ?_) a i hi
    · rw [Fin.ext_iff, hs0, hs]
      omega
    · rw [hvdef]
      obtain ⟨xr, xs, xo⟩ := x
      have := hpath b
      by_cases h0 : o.1 = 0
      · have hr1 : (rowOf φ.length o.1 : ℕ) = 1 := by omega
        rw [ite_eq_left h0]
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, hr1, ne_eq, not_true_eq_false,
          false_and, or_false, true_and]
        tauto
      · rw [ite_eq_right h0]
        simp only [Prod.mk.injEq, Fin.ext_iff, hr, ofNat_val (show o.1 < φ.length + 1 by omega)]
        constructor
        · rintro ⟨h3, h4, h5⟩
          exact ⟨h4, Or.inr ⟨by omega, by omega, h5⟩⟩
        · rintro ⟨h4, h5 | h5⟩
          · omega
          · exact ⟨by omega, h4, h5.2.2⟩
  · exact cell_uu φ _ _ b hcs _ (by rw [hs0, hs])
  · rw [hv', hvdef]
    by_cases h0 : o.1 = 0
    · rw [ite_eq_left h0]
      exact cell_vv_top φ _ _ b hcs (by omega)
    · rw [ite_eq_right h0]
      exact cell_vv_mid φ _ _ b hcs _ (by rw [ofNat_val (by omega), hr])

theorem litCells_cell_inj {φ : CNF} {V : ℕ} {o o' : ℕ × ℕ} (ho : o ∈ litCells φ V)
    (ho' : o' ∈ litCells φ V) (h1 : (rowOf φ.length o.1 : ℕ) = rowOf φ.length o'.1)
    (h2 : (colOf V o.2 : ℕ) = colOf V o'.2) : o = o' := by
  obtain ⟨a1, a2, -⟩ := mem_litCells'.1 ho
  obtain ⟨b1, b2, -⟩ := mem_litCells'.1 ho'
  rw [rowOf_val_of_lt a1, rowOf_val_of_lt b1] at h1
  rw [colOf_val_of_lt a2, colOf_val_of_lt b2] at h2
  exact Prod.ext (by omega) (by omega)

/-- **The exclusive-or gadgets of the grid eliminated.** Let $\varphi$ be a dense CNF formula with
$m$ clauses, $V, k \in \mathbb{N}$, and $L$ the set of literal cells of $\varphi$ (the pairs $(i,
j)$ with $i < m$, $j < V$ and slot $j$ of clause $i$ holding a literal). Over a commutative ring in
which $2^k = 0$, the permanent of the grid matrix with its ladders eliminated (with parameters $m$,
$V$ and $k$) equals $2^{|L|}$ times the sum, over the subsets $T$ of
$L$, of the permanent of the grid after the exclusive-or stage for $T$. -/
theorem pm_gridInt_eq (φ : CNF) (V k : ℕ) (h2 : (2 : R) ^ k = 0) :
    pm (gridInt φ φ.length V k : Matrix _ _ R) =
      2 ^ (litCells φ V).card * ∑ T ∈ (litCells φ V).powerset,
        pm (gridW φ φ.length V k T : Matrix _ _ R) := by
  refine pm_xor_family _ _ _ _ _ _ _ (fun o ho => gridInt_xorSpec φ V k h2 o ho)
    (fun o ho o' ho' hoo' a b h => hoo' ?_) (fun o ho o' ho' _ a => ?_) (fun o ho o' ho' => ?_)
  · simp only [xorG, Prod.mk.injEq] at h
    exact litCells_cell_inj ho ho' (congrArg Fin.val h.1) (congrArg Fin.val h.2.1)
  · obtain ⟨b1, b2, hs'⟩ := mem_litCells'.1 ho'
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs'
    have hp : ∀ c : Bool, ((if c then 1 else 2 : Fin 9) : ℕ) ≠ 3 + a ∧
        ((if c then 1 else 2 : Fin 9) : ℕ) ≠ 0 := fun c => by cases c <;> simp <;> omega
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp [xorG, xorU] at h
    · unfold xorV at h
      split_ifs at h
      · simp [xorG] at h
      · simp only [xorG, Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff, hb, pathOff_some] at h
        exact (hp b).1 h.2.2.symm
    · simp [xorG, xorU'] at h
    · simp only [xorG, xorV', Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff, hb, pathOff_some] at h
      exact (hp b).1 h.2.2.symm
  · obtain ⟨a1, a2, hs⟩ := mem_litCells'.1 ho
    obtain ⟨b1, b2, hs'⟩ := mem_litCells'.1 ho'
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hs'
    have hp : ∀ c : Bool, ((if c then 1 else 2 : Fin 9) : ℕ) ≠ 0 := fun c => by cases c <;> simp
    have hvdef : ∀ q : ℕ × ℕ, ∀ c, slotAt φ q.1 q.2 = some c →
        (xorV φ q : Vtx φ.length V k) = if q.1 = 0 then (0, colOf V q.2, .inl 0)
          else (Fin.ofNat (φ.length + 1) q.1, colOf V q.2, .inl (if c then 1 else 2)) :=
      fun q c hq => by simp [xorV, hq, pathOff_some]
    refine ⟨fun h => ?_, fun hoo' => ⟨fun h => hoo' ?_, fun h => hoo' ?_⟩⟩
    · rw [hvdef o' b' hb'] at h
      by_cases h0 : o'.1 = 0
      · rw [ite_eq_left h0] at h
        simp only [xorU, Prod.mk.injEq, Fin.ext_iff, rowOf_val_of_lt a1, Fin.val_zero] at h
        omega
      · rw [ite_eq_right h0] at h
        simp only [xorU, Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff] at h
        exact hp b' h.2.2.symm
    · simp only [xorU, Prod.mk.injEq, Fin.ext_iff, ofNat_val (show o.2 < V + 1 by omega),
        ofNat_val (show o'.2 < V + 1 by omega)] at h
      refine litCells_cell_inj ho ho' h.1 ?_
      rw [colOf_val_of_lt a2, colOf_val_of_lt b2]
      omega
    · rw [hvdef o b hb, hvdef o' b' hb'] at h
      have e1 := ofNat_val (show o.1 < φ.length + 1 by omega)
      have e2 := ofNat_val (show o'.1 < φ.length + 1 by omega)
      by_cases h0 : o.1 = 0 <;> by_cases h0' : o'.1 = 0
      · rw [ite_eq_left h0, ite_eq_left h0'] at h
        simp only [Prod.mk.injEq] at h
        exact litCells_cell_inj ho ho' (by rw [rowOf_val_of_lt a1, rowOf_val_of_lt b1]; omega)
          (congrArg Fin.val h.2.1)
      · rw [ite_eq_left h0, ite_eq_right h0'] at h
        have := congrArg (fun x : Vtx φ.length V k => (x.1 : ℕ)) h
        simp only [Fin.val_zero] at this
        omega
      · rw [ite_eq_right h0, ite_eq_left h0'] at h
        have := congrArg (fun x : Vtx φ.length V k => (x.1 : ℕ)) h
        simp only [Fin.val_zero] at this
        omega
      · rw [ite_eq_right h0, ite_eq_right h0'] at h
        have h3 := congrArg (fun x : Vtx φ.length V k => (x.1 : ℕ)) h
        have h4 := congrArg (fun x : Vtx φ.length V k => (x.2.1 : ℕ)) h
        simp only at h3 h4
        exact litCells_cell_inj ho ho' (by rw [rowOf_val_of_lt a1, rowOf_val_of_lt b1]; omega) h4

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
