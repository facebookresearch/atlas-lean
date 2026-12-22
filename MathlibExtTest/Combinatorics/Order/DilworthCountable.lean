/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Order.DilworthCountable
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Defs.PartialOrder

@[expose] public section

namespace MathlibExt.Combinatorics.Order.DilworthCountable

-- A1: Empty carrier at k=0 succeeds.
example : ∃ c : Empty → Fin 0, ∀ i : Fin 0, IsChain (· ≤ ·) {a | c a = i} := by
  have h : ∀ A : Finset Empty, IsAntichain (· ≤ ·) (A : Set Empty) → A.card ≤ 0 := by
    intro A _
    rw [Finset.eq_empty_of_isEmpty A, Finset.card_empty]
  exact exists_chain_coloring_of_forall_antichain_card_le h

-- A1: A nonempty carrier cannot satisfy width zero.
example {α : Type*} [PartialOrder α] [Nonempty α] :
    ¬ ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ 0 := by
  intro h
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  have hA : IsAntichain (· ≤ ·) (({a} : Finset α) : Set α) := by
    rw [Finset.coe_singleton]
    exact IsAntichain.singleton
  have hle := h {a} hA
  rw [Finset.card_singleton] at hle
  omega

-- A2: Integers have width one.
theorem int_antichain_card_le_one {A : Finset ℤ}
    (hA : IsAntichain (· ≤ ·) (A : Set ℤ)) : A.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  have hle := le_total a b
  rcases hle with h | h
  · exact hA (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hne h
  · exact hA (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr ha) (Ne.symm hne) h

-- A2: One infinite chain covers the integers.
example : ∃ c : ℤ → Fin 1, ∃ i : Fin 1,
    IsChain (· ≤ ·) {a | c a = i} ∧ {a | c a = i}.Infinite := by
  obtain ⟨c, hc⟩ :=
    exists_chain_coloring_of_forall_antichain_card_le
      (fun _ hA => int_antichain_card_le_one hA)
  refine ⟨c, 0, hc 0, ?_⟩
  have huniv : {a : ℤ | c a = 0} = Set.univ := by
    ext a
    simp [Fin.eq_zero (c a)]
  rw [huniv]
  exact Set.infinite_univ

/-- Two disjoint copies of `ℕ`, ordered only within equal first coordinates. -/
def TwoChains := Fin 2 × ℕ

instance : DecidableEq TwoChains := inferInstanceAs (DecidableEq (Fin 2 × ℕ))

instance : PartialOrder TwoChains where
  le a b := a.1 = b.1 ∧ a.2 ≤ b.2
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  le_antisymm := by
    intro a b hab hba
    exact Prod.ext hab.1 (le_antisymm hab.2 hba.2)

theorem twoChains_le {a b : TwoChains} : a ≤ b ↔ a.1 = b.1 ∧ a.2 ≤ b.2 :=
  Iff.rfl

-- A3: Two chains suffice.
theorem twoChains_antichain_card_le_two {A : Finset TwoChains}
    (hA : IsAntichain (· ≤ ·) (A : Set TwoChains)) : A.card ≤ 2 := by
  classical
  by_contra hlt
  have hlt' : 2 < A.card := by omega
  have hcard : (Finset.univ : Finset (Fin 2)).card < A.card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hlt'
  obtain ⟨x, hx, y, hy, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.univ) (s := A)
      (f := fun a : TwoChains => a.1) hcard
      (fun a _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have hle := le_total x.2 y.2
  rcases hle with h | h
  · have hxy : x ≤ y := ⟨heq, h⟩
    exact hA (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hne hxy
  · have hyx : y ≤ x := ⟨heq.symm, h⟩
    exact hA (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hx) (Ne.symm hne) hyx

example : ∃ c : TwoChains → Fin 2, ∀ i : Fin 2, IsChain (· ≤ ·) {a | c a = i} :=
  exists_chain_coloring_of_forall_antichain_card_le
    (fun _ hA => twoChains_antichain_card_le_two hA)

-- A3: One chain does not suffice.
example : ¬ ∃ c : TwoChains → Fin 1, ∀ i : Fin 1, IsChain (· ≤ ·) {a | c a = i} := by
  intro hex
  obtain ⟨c, hc⟩ := hex
  let a : TwoChains := (0, 0)
  let b : TwoChains := (1, 0)
  have ha0 : c a = 0 := Fin.eq_zero _
  have hb0 : c b = 0 := Fin.eq_zero _
  have haMem : a ∈ {x : TwoChains | c x = 0} := ha0
  have hbMem : b ∈ {x : TwoChains | c x = 0} := hb0
  have hne : a ≠ b := by
    intro heq
    have hfst : (0 : Fin 2) = 1 := congrArg (fun x : TwoChains => x.1) heq
    exact absurd hfst (by decide)
  have hchain := hc 0 haMem hbMem hne
  have hnab : ¬ a ≤ b := by
    intro hle
    exact absurd hle.1 (by decide)
  have hnba : ¬ b ≤ a := by
    intro hle
    exact absurd hle.1 (by decide)
  rcases hchain with h | h
  · exact hnab h
  · exact hnba h

/-- `Fin 3` with the discrete order. -/
def DiscreteFin3 := Fin 3

instance : Fintype DiscreteFin3 := inferInstanceAs (Fintype (Fin 3))
instance : DecidableEq DiscreteFin3 := inferInstanceAs (DecidableEq (Fin 3))
instance : PartialOrder DiscreteFin3 where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

theorem discreteFin3_le {a b : DiscreteFin3} : a ≤ b ↔ a = b :=
  Iff.rfl

theorem discreteFin3_isAntichain_univ :
    IsAntichain (· ≤ ·) ((Finset.univ : Finset DiscreteFin3) : Set DiscreteFin3) := by
  intro x _ y _ hne hle
  exact hne hle

-- A4: Discrete `Fin 3` needs three colors; two do not suffice.
example : ∃ c : DiscreteFin3 → Fin 3, ∀ i : Fin 3, IsChain (· ≤ ·) {a | c a = i} := by
  have hcard : Fintype.card DiscreteFin3 = 3 := Fintype.card_fin 3
  have h : ∀ A : Finset DiscreteFin3,
      IsAntichain (· ≤ ·) (A : Set DiscreteFin3) → A.card ≤ 3 := by
    intro A _
    have hle := Finset.card_le_univ A
    omega
  exact exists_chain_coloring_of_forall_antichain_card_le h

example : ¬ ∀ A : Finset DiscreteFin3,
    IsAntichain (· ≤ ·) (A : Set DiscreteFin3) → A.card ≤ 2 := by
  intro h
  have hcard : Fintype.card DiscreteFin3 = 3 := Fintype.card_fin 3
  have hle := h Finset.univ discreteFin3_isAntichain_univ
  have huniv : (Finset.univ : Finset DiscreteFin3).card = Fintype.card DiscreteFin3 :=
    Finset.card_univ
  omega

/-- `ℕ` with the discrete order. -/
def DiscreteNat := ℕ

instance : DecidableEq DiscreteNat := inferInstanceAs (DecidableEq ℕ)
instance : PartialOrder DiscreteNat where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

-- A4: Arbitrarily large finite antichains in an infinite discrete order.
theorem discreteNat_large_antichain (m : ℕ) :
    ∃ A : Finset DiscreteNat,
      IsAntichain (· ≤ ·) (A : Set DiscreteNat) ∧ A.card = m := by
  classical
  refine ⟨Finset.range m, ?_, Finset.card_range m⟩
  intro x _ y _ hne hle
  exact hne hle

example : ∀ k : ℕ, ¬ ∀ A : Finset DiscreteNat,
    IsAntichain (· ≤ ·) (A : Set DiscreteNat) → A.card ≤ k := by
  intro k h
  obtain ⟨A, hA, hcard⟩ := discreteNat_large_antichain (k + 1)
  have hle := h A hA
  omega

end MathlibExt.Combinatorics.Order.DilworthCountable
