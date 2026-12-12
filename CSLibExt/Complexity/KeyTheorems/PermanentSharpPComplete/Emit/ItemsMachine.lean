/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Emit.ItemsMachine.Total

/-!
# A polynomial-time machine for the items stage

The first stage of the grid-matrix emitter: from the dense encoding of a CNF formula, the bit
encoding of the items of the grid matrix. The items machine (`Grid.ItemsMachine.prog`) computes
the total function `Grid.itemsMap g` on every bit list within `c (n + 1)⁴` steps for inputs of
length `n`, with `c` depending on the grid rule only.

## Main results

* `Grid.isPolyTime_itemsMap`: `itemsMap g` is polynomial-time computable.
* `Grid.itemsMap_encodeCNF` (in `ItemsMachine.Spec`): on the dense encoding of a nonempty formula
  whose clauses all have `V` slots, `itemsMap g` gives the bit encoding of the grid items with
  ladder length `GridRule.ladderLen φ V`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

open Turing Function MetaMathlibExt.TM2Program

namespace ItemsMachine

variable (g : GridRule)

/-! ### The length of the output -/

theorem itemBits_length (y : ℕ × ℕ × ℕ × ℕ) :
    (itemBits y).length = y.1 + y.2.1 + y.2.2.1 + y.2.2.2 + 4 := by
  simp [itemBits, unary]
  omega

theorem itemsBits_length_le (L : List (ℕ × ℕ × ℕ × ℕ)) (B : ℕ)
    (h : ∀ y ∈ L, (itemBits y).length ≤ B) : (itemsBits L).length ≤ L.length * B := by
  induction L with
  | nil => simp [itemsBits]
  | cons y L ih =>
    rw [itemsBits_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h₁ := h y (by simp)
    have h₂ := ih fun z hz => h z (by simp [hz])
    omega

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun b hb => h b (by simp [hb]),
      List.length_cons, Nat.succ_mul]
    omega

theorem gridItems_length (m V k : ℕ) (c : ℕ → ℕ → ℕ) :
    (g.gridItems m V k c).length = (m + 1) * ((V + 1) * (g.B₀ + g.B₁ * k)) := by
  unfold GridRule.gridItems
  rw [length_flatMap_const _ _ ((V + 1) * (g.B₀ + g.B₁ * k)), List.length_range]
  intro r _
  rw [length_flatMap_const _ _ (g.B₀ + g.B₁ * k), List.length_range]
  intro s _
  unfold GridRule.cellItems
  rw [List.length_append, List.length_map, List.length_range,
    length_flatMap_const _ _ k (fun _ _ => by simp), List.length_range]

/-- **Bound on descriptor codes.** The descriptor code `descCode 2 3 3 (B₀ + B₁) 3` of the grid
rule `g`, that is $2 + 3(3 + 4(3 + 4(B_0 + B_1 + 3K)))$ with $K$ the number of offset kinds. -/
def descMax : ℕ := 2 + 3 * (3 + 4 * (3 + 4 * (g.B₀ + g.B₁ + g.nKinds * 3)))

theorem descCode_le {p fr fs κ fj : ℕ} (hp : p ≤ 2) (hfr : fr ≤ 3) (hfs : fs ≤ 3)
    (hκ : κ ≤ g.B₀ + g.B₁) (hfj : fj ≤ 3) : g.descCode p fr fs κ fj ≤ descMax g := by
  unfold GridRule.descCode descMax
  gcongr

theorem bflags_le (n a : ℕ) : bflags n a ≤ 3 := by
  unfold bflags
  split_ifs <;> omega

theorem rawCode_le (x : List Bool) (V r s : ℕ) : rawCode x V r s ≤ 2 := by
  unfold rawCode pairCode
  split_ifs <;> omega

theorem gridItems_bits_le (x : List Bool) (m V k : ℕ) :
    ∀ y ∈ g.gridItems m V k (rawCode x V), (itemBits y).length ≤ descMax g + m + V + k + 4 := by
  intro y hy
  simp only [GridRule.gridItems, List.mem_flatMap, List.mem_range] at hy
  obtain ⟨r, hr, s, hs, hy⟩ := hy
  simp only [GridRule.cellItems, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range] at hy
  rw [itemBits_length]
  rcases hy with ⟨a, ha, rfl⟩ | ⟨ℓ, hℓ, j, hj, rfl⟩
  · have := descCode_le g (rawCode_le x V r s) (bflags_le (m + 1) r) (bflags_le (V + 1) s)
      (show a ≤ g.B₀ + g.B₁ by omega) (bflags_le k 0)
    dsimp only
    omega
  · have := descCode_le g (rawCode_le x V r s) (bflags_le (m + 1) r) (bflags_le (V + 1) s)
      (show g.B₀ + ℓ ≤ g.B₀ + g.B₁ by omega) (bflags_le k j)
    dsimp only
    omega

/-! ### The time bound -/

/-- **Constant of the time bound.** The number
$34 + (11 + 15 B_0 + 85 B_1) + (B_0 + 3 B_1)(D + 9)$ with $D$ = `descMax g`. -/
def cpoly : ℕ := 34 + (11 + 15 * g.B₀ + 85 * g.B₁) + (g.B₀ + 3 * g.B₁) * (descMax g + 9)

theorem bound_arith (B₀ B₁ D n m V k cb rb out : ℕ) (hm : m ≤ n) (hV : V ≤ n)
    (hk : k ≤ 3 * n + 1)
    (hcb : cb = 9 + B₀ * (2 * (m + V) + 11) + B₁ * (k * (2 * (m + V + k) + 14) + 3 * k + 4))
    (hrb : rb = 3 * V + 12 + (V + 1) * (cb + 2))
    (hout : out ≤ (m + 1) * ((V + 1) * (B₀ + B₁ * k)) * (D + m + V + k + 4)) :
    4 * n + 4 + (2 * m + 2 * k + 6) + (m + 1) * rb + (out + 1) ≤
      (34 + (11 + 15 * B₀ + 85 * B₁) + (B₀ + 3 * B₁) * (D + 9)) * (n + 1) ^ 4 := by
  obtain ⟨N, hN⟩ : ∃ N, N = n + 1 := ⟨_, rfl⟩
  rw [← hN]
  have hN1 : 1 ≤ N := by omega
  have hN2 : N ≤ N ^ 2 := by nlinarith
  have hN3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hN4 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hN2' : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
  set G := 11 + 15 * B₀ + 85 * B₁ with hG
  have hc : cb + 2 ≤ G * N ^ 2 := by
    have a₁ : 2 * (m + V) + 11 ≤ 15 * N := by omega
    have a₂ : k * (2 * (m + V + k) + 14) ≤ 72 * N ^ 2 := by
      calc k * (2 * (m + V + k) + 14) ≤ (3 * N) * (24 * N) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = 72 * N ^ 2 := by ring
    have b₁ : B₀ * (2 * (m + V) + 11) ≤ 15 * B₀ * N ^ 2 := by
      calc B₀ * (2 * (m + V) + 11) ≤ B₀ * (15 * N ^ 2) :=
            Nat.mul_le_mul_left _ (a₁.trans (Nat.mul_le_mul_left 15 hN2))
        _ = 15 * B₀ * N ^ 2 := by ring
    have b₂ : B₁ * (k * (2 * (m + V + k) + 14) + 3 * k + 4) ≤ 85 * B₁ * N ^ 2 := by
      calc B₁ * (k * (2 * (m + V + k) + 14) + 3 * k + 4) ≤ B₁ * (85 * N ^ 2) :=
            Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left 13 hN2; omega)
        _ = 85 * B₁ * N ^ 2 := by ring
    have e : G * N ^ 2 = 11 * N ^ 2 + 15 * B₀ * N ^ 2 + 85 * B₁ * N ^ 2 := by rw [hG]; ring
    omega
  have hr : rb ≤ (15 + G) * N ^ 3 := by
    have e₁ : (V + 1) * (cb + 2) ≤ N * (G * N ^ 2) := Nat.mul_le_mul (by omega) hc
    have e₂ : 3 * V + 12 ≤ 15 * N ^ 3 := by omega
    have e₃ : N * (G * N ^ 2) = G * N ^ 3 := by ring
    have e₄ : (15 + G) * N ^ 3 = 15 * N ^ 3 + G * N ^ 3 := by ring
    omega
  have hrows : (m + 1) * rb ≤ (15 + G) * N ^ 4 := by
    calc (m + 1) * rb ≤ N * ((15 + G) * N ^ 3) := Nat.mul_le_mul (by omega) hr
      _ = (15 + G) * N ^ 4 := by ring
  have hout' : out ≤ (B₀ + 3 * B₁) * (D + 9) * N ^ 4 := by
    have i₁ : B₀ + B₁ * k ≤ (B₀ + 3 * B₁) * N := by
      have : B₁ * k ≤ B₁ * (3 * N) := Nat.mul_le_mul_left _ (by omega)
      have e : (B₀ + 3 * B₁) * N = B₀ * N + B₁ * (3 * N) := by ring
      have : B₀ ≤ B₀ * N := Nat.le_mul_of_pos_right _ hN1
      omega
    have i₂ : (m + 1) * ((V + 1) * (B₀ + B₁ * k)) ≤ N * (N * ((B₀ + 3 * B₁) * N)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) i₁)
    have i₃ : D + m + V + k + 4 ≤ (D + 9) * N := by
      have e : (D + 9) * N = D * N + 9 * N := by ring
      have : D ≤ D * N := Nat.le_mul_of_pos_right _ hN1
      omega
    calc out ≤ (m + 1) * ((V + 1) * (B₀ + B₁ * k)) * (D + m + V + k + 4) := hout
      _ ≤ (N * (N * ((B₀ + 3 * B₁) * N))) * ((D + 9) * N) := Nat.mul_le_mul i₂ i₃
      _ = (B₀ + 3 * B₁) * (D + 9) * N ^ 4 := by ring
  have hlin : 4 * n + 4 + (2 * m + 2 * k + 6) + 1 ≤ 19 * N ^ 4 := by
    have : N ≤ N ^ 4 := hN2.trans (hN3.trans hN4)
    omega
  have e : (34 + G + (B₀ + 3 * B₁) * (D + 9)) * N ^ 4 =
      19 * N ^ 4 + (15 + G) * N ^ 4 + (B₀ + 3 * B₁) * (D + 9) * N ^ 4 := by ring
  omega

theorem totalB_le (x : List Bool) : totalB g x ≤ cpoly g * (x.length + 1) ^ 4 := by
  obtain ⟨h₁, h₂, h₃⟩ := pstats_le true (pairsOf x)
  have hp := pairsOf_length x
  refine bound_arith g.B₀ g.B₁ (descMax g) x.length (σ0 x).m (σ0 x).V (σ0 x).k
    (cellBm g (σ0 x)) (rowB g (σ0 x)) (itemsMap g x).length (by simp only [σ0]; omega)
    (by simp only [σ0]; omega) (by simp only [σ0]; omega) rfl rfl ?_
  have hb := itemsBits_length_le _ _ (gridItems_bits_le g x (σ0 x).m (σ0 x).V (σ0 x).k)
  rw [gridItems_length] at hb
  exact hb

/-- **The items machine as a host component:** the Boolean stacks `K`, the labels
`Lab g.nKinds`, the program `prog g`, and the list of all fifteen stacks. -/
abbrev component : Cslib.Complexity.Host.Comp where
  K := K
  Γ := Γ
  finΓ _ := inferInstanceAs (Fintype Bool)
  L := Lab g.nKinds
  prog := prog g
  ks := [.X, .T, .P, .M, .V, .Kc, .R, .Rr, .S, .Sr, .J, .Jr, .Tmp, .Buf, .O]
  ks_nodup := by decide
  mem_ks k := by cases k <;> simp

end ItemsMachine

open ItemsMachine in
/-- **The items map is polynomial-time computable.** For every grid rule $g$, the function
`itemsMap g` from bit lists to bit lists is polynomial-time computable for the canonical
bitstring encodings. -/
theorem isPolyTime_itemsMap (g : GridRule) : ComplexityTheory.IsPolyTime (itemsMap g) := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := component g)
    (cX := K.X) (cO := K.O) (gX := id) (start := Lab.rev) (done := Lab.done)
    (Equiv.refl Bool) (itemsMap g)
    (Polynomial.C (cpoly g) * (Polynomial.X + 1) ^ 4) rfl
  intro x
  obtain ⟨v, S, hr, ho⟩ := total_run g x
  have hs : update (fun _ => []) K.X (x.map id) = init x := by
    funext k
    cases k <;> simp [init, st0]
  refine ⟨v, S, ?_, ?_⟩
  · rw [hs]
    refine hr.mono ?_
    simpa using totalB_le g x
  · simpa using ho

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
