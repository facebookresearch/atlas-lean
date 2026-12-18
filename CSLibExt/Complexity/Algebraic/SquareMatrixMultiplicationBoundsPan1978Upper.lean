/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds
public import CSLibExt.Complexity.Algebraic.StrassenCircuit
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Pan's 1978 bound on the square exponent

`pan1978Upper` proves the square arithmetic-circuit exponent bound
$\omega(F) \le \log_{70} 143640$ from Pan's 1978 paper. The proof uses the polynomial
decomposition of Bini, Capovani, Lotti and Romani and extracts coefficients over the given field.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic MatrixMultiplicationExponent
open scoped BigOperators

universe u v

private abbrev Term (R : Type u) [Mul R] (I J K : Type) :=
  RankOneTrilinearTerm R (I × J) (J × K) (K × I)

private def coefficient (R : Type u) [Zero R] [One R] {I J K : Type}
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (a : I × J) (b : J × K) (c : K × I) : R :=
  if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0

section Circuit

variable {F : Type u} [Field F] {J S : Type} [Fintype J] [Fintype S] [DecidableEq J]

private theorem contract_decomposition (t : S → Term F J J J)
    (ht : ∀ a b c, ∑ s, (t s).eval a b c = coefficient F a b c)
    (A B : Matrix J J F) (i k : J) :
    ∑ s, (t s).right (k, i) *
      ((∑ a : J × J, (t s).left a * A a.1 a.2) *
        (∑ b : J × J, (t s).middle b * B b.1 b.2)) = (A * B) i k := by
  classical
  calc
    _ = ∑ a : J × J, ∑ b : J × J, (∑ s, (t s).eval a b (k, i)) *
        (A a.1 a.2 * B b.1 b.2) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun s _ => by simp only [RankOneTrilinearTerm.eval]; ring
    _ = _ := by
      simp_rw [ht, coefficient, Fintype.sum_prod_type]
      rw [Matrix.mul_apply]
      have h (a j j' b : J) :
          (if j = j' ∧ b = k ∧ i = a then A a j * B j' b else 0) =
          (if i = a then if j = j' then if b = k then A a j * B j' b else 0 else 0
            else 0) := by
        split_ifs <;> simp_all
      simp only [ite_mul, one_mul, zero_mul, h, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

end Circuit

private abbrev PowerIndex (J : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => J × PowerIndex J n

private instance powerFintype {J : Type} [Fintype J] : (n : ℕ) → Fintype (PowerIndex J n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd _ _ inferInstance (powerFintype n)

private theorem card_powerIndex (J : Type) [Fintype J] (k : ℕ) :
    Fintype.card (PowerIndex J k) = Fintype.card J ^ k := by
  induction k with
  | zero => exact Fintype.card_unit
  | succ k ih =>
    change Fintype.card (J × PowerIndex J k) = _
    rw [Fintype.card_prod, ih, pow_succ, Nat.mul_comm]

-- The circuit construction uses the gate tape from the rectangular operation/rank bridge.
private abbrev Value (I : Type) (F : Type u) := (I → F) → F

private structure Tape (I : Type) (F : Type u) [Field F] where
  size : ℕ
  value : ℕ → Value I F
  valid (i : ℕ) (hi : i < size) : ∃ g : ArithmeticGate F I i,
    ∀ x, g.evaluate x (fun j => value j x) = value i x

private def wires {F : Type u} [Field F] {I : Type} (p : Tape I F) : Set (Value I F) :=
  {f | ∃ a : ArithmeticOperand F I p.size, ∀ x, a.evaluate x (fun j => p.value j x) = f x}

private theorem wires_node {F : Type u} [Field F] {I : Type} (p : Tape I F) {i : ℕ}
    (hi : i < p.size) :
    p.value i ∈ wires p := ⟨.node ⟨i, hi⟩, fun _ => rfl⟩

private theorem wires_const {F : Type u} [Field F] {I : Type} (p : Tape I F) (a : F) :
    (fun _ => a) ∈ wires p :=
  ⟨.constant a, fun _ => rfl⟩

private theorem wires_input {F : Type u} [Field F] {I : Type} (p : Tape I F) (i : I) :
    (fun x => x i) ∈ wires p :=
  ⟨.input i, fun _ => rfl⟩

private theorem append_gate {F : Type u} [Field F] {I : Type} (p : Tape I F)
    (g : ArithmeticGate F I p.size) (f : Value I F)
    (hg : ∀ x, g.evaluate x (fun j => p.value j x) = f x) :
    ∃ q : Tape I F, q.size = p.size + 1 ∧ wires p ⊆ wires q ∧ f ∈ wires q := by
  let v (i : ℕ) := if i = p.size then f else p.value i
  have old {i : ℕ} (hi : i < p.size) : v i = p.value i := by simp [v, hi.ne]
  have last : v p.size = f := by simp [v]
  let q : Tape I F := {
    size := p.size + 1
    value := v
    valid := by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · obtain ⟨a, ha⟩ := p.valid i h
        exact ⟨a, fun x => by simpa only [old h, old (Nat.lt_trans (Fin.isLt _) h)] using ha x⟩
      · exact ⟨g, fun x => by simpa only [old (Fin.isLt _), last] using hg x⟩ }
  refine ⟨q, rfl, ?_, ?_⟩
  · rintro _ ⟨a, ha⟩
    cases a with
    | constant c => exact ⟨.constant c, ha⟩
    | input i => exact ⟨.input i, ha⟩
    | node i =>
      refine ⟨.node ⟨i, Nat.lt_succ_of_lt i.isLt⟩, fun x => ?_⟩
      exact (congrFun (old i.isLt) x).trans (ha x)
  · simpa only [q, last] using wires_node q (i := p.size) (Nat.lt_succ_self _)

private def Builds {F : Type u} [Field F] {I : Type} (s : Set (Value I F)) (n : ℕ)
    (t : Set (Value I F)) : Prop :=
  ∀ p : Tape I F, s ⊆ wires p → ∃ q : Tape I F,
    q.size ≤ p.size + n ∧ wires p ⊆ wires q ∧ t ⊆ wires q

private theorem free {F : Type u} [Field F] {I : Type} {s t : Set (Value I F)}
    (h : t ⊆ s) : Builds s 0 t :=
  fun p hp => ⟨p, by simp, Set.Subset.rfl, h.trans hp⟩

private theorem weaken {F : Type u} [Field F] {I : Type} {s t t' : Set (Value I F)} {n m : ℕ}
    (h : Builds s n t) (hn : n ≤ m) (ht : t' ⊆ t) : Builds s m t' := by
  intro p hp
  obtain ⟨q, hq, hkeep, htq⟩ := h p hp
  exact ⟨q, by omega, hkeep, ht.trans htq⟩

private theorem seq {F : Type u} [Field F] {I : Type} {s t v : Set (Value I F)} {n m : ℕ}
    (a : Builds s n t) (b : Builds t m v) : Builds s (n + m) v := by
  intro p hp
  obtain ⟨q, hq, hpq, ht⟩ := a p hp
  obtain ⟨r, hr, hqr, hv⟩ := b q ht
  exact ⟨r, by omega, hpq.trans hqr, hv⟩

private theorem both {F : Type u} [Field F] {I : Type} {s t v : Set (Value I F)} {n m : ℕ}
    (a : Builds s n t) (b : Builds s m v) : Builds s (n + m) (t ∪ v) := by
  intro p hp
  obtain ⟨q, hq, hpq, ht⟩ := a p hp
  obtain ⟨r, hr, hqr, hv⟩ := b q (hp.trans hpq)
  exact ⟨r, by omega, hpq.trans hqr, Set.union_subset (ht.trans hqr) hv⟩

private theorem family {F : Type u} [Field F] {I : Type} {J : Type} [Fintype J]
    {s : Set (Value I F)}
    {t : J → Set (Value I F)} {n : J → ℕ} (h : ∀ j, Builds s (n j) (t j)) :
    Builds s (∑ j, n j) (⋃ j, t j) := by
  classical
  suffices ∀ a : Finset J, Builds s (∑ j ∈ a, n j) (⋃ j ∈ a, t j) by
    simpa using this Finset.univ
  intro a
  induction a using Finset.induction_on with
  | empty => simpa using (free (s := s) (Set.empty_subset s))
  | @insert j a hj ih =>
    simpa [hj] using both (h j) ih

private inductive Op | add | mul

private def Op.act {F : Type u} [Field F] {I : Type} (op : Op) (a b : Value I F) : Value I F :=
  match op with
  | .add => a + b
  | .mul => a * b

private theorem one_gate {F : Type u} [Field F] {I : Type} {s : Set (Value I F)} (op : Op)
    {a b : Value I F}
    (ha : a ∈ s) (hb : b ∈ s) : Builds s 1 {op.act a b} := by
  intro p hp
  obtain ⟨v, hv⟩ := hp ha
  obtain ⟨w, hw⟩ := hp hb
  let g : ArithmeticGate F I p.size := match op with
    | .add => .add v w
    | .mul => .mul v w
  have hg (x) : g.evaluate x (fun j => p.value j x) = op.act a b x := by
    cases op <;> simp [g, ArithmeticGate.evaluate, Op.act, hv, hw]
  obtain ⟨q, hq, hkeep, hout⟩ := append_gate p g _ hg
  exact ⟨q, hq.le, hkeep, Set.singleton_subset_iff.mpr hout⟩

private theorem mono_source {F : Type u} [Field F] {I : Type}
    {s s' t : Set (Value I F)} {n : ℕ} (h : Builds s n t) (hs : s ⊆ s') :
    Builds s' n t := fun p hp => h p (hs.trans hp)

private theorem builds_constant {F : Type u} [Field F] {I : Type}
    (s : Set (Value I F)) (r : F) : Builds s 0 {fun _ => r} := by
  intro p _
  exact ⟨p, by simp, Set.Subset.rfl, Set.singleton_subset_iff.mpr (wires_const p r)⟩

private theorem builds_scale {F : Type u} [Field F] {I : Type}
    {s : Set (Value I F)} (r : F) (a : Value I F) (ha : a ∈ s) :
    Builds s 1 {r • a} := by
  intro p hp
  obtain ⟨v, hv⟩ := hp ha
  let g : ArithmeticGate F I p.size := .mul (.constant r) v
  have hg (x) : g.evaluate x (fun j => p.value j x) = (r • a) x := by
    change r * v.evaluate x (fun j => p.value j x) = r * a x
    rw [hv x]
  obtain ⟨q, hq, hkeep, hout⟩ := append_gate p g _ hg
  exact ⟨q, hq.le, hkeep, Set.singleton_subset_iff.mpr hout⟩

private theorem builds_linear {F : Type u} [Field F] {I J : Type} [Fintype J]
    {s : Set (Value I F)} (coeff : J → F) (a : J → Value I F) (ha : ∀ j, a j ∈ s) :
    Builds s (2 * Fintype.card J) {∑ j, coeff j • a j} := by
  classical
  suffices ∀ t : Finset J, Builds s (2 * t.card) {∑ j ∈ t, coeff j • a j} by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    change Builds s 0 {fun _ => (0 : F)}
    exact builds_constant s 0
  | @insert j t hj ih =>
    have hc := builds_scale (coeff j) (a j) (ha j)
    have hboth := both hc ih
    have hout := one_gate .add
      (Set.mem_union_left {∑ k ∈ t, coeff k • a k} (Set.mem_singleton (coeff j • a j)))
      (Set.mem_union_right {coeff j • a j} (Set.mem_singleton (∑ k ∈ t, coeff k • a k)))
    have hseq := seq hboth hout
    convert hseq using 1 <;> simp [Finset.sum_insert, hj, Op.act]
    omega

private def entries {F : Type u} {I J K : Type}
    (M : Matrix J K (Value I F)) : Set (Value I F) :=
  Set.range fun ij : J × K => M ij.1 ij.2

private theorem entry {F : Type u} {I J K : Type}
    (M : Matrix J K (Value I F)) (i : J) (j : K) : M i j ∈ entries M :=
  ⟨(i, j), rfl⟩

private theorem builds_linear_entries {F : Type u} [Field F] {I J K S : Type}
    [Fintype J] [Fintype K] [Fintype S] {s : Set (Value I F)}
    (coeff : J → K → S → F) (a : J → K → S → Value I F)
    (ha : ∀ j k t, a j k t ∈ s) :
    Builds s (Fintype.card J * Fintype.card K * (2 * Fintype.card S))
      (entries (fun j k => ∑ t, coeff j k t • a j k t)) := by
  have h (jk : J × K) := builds_linear (coeff jk.1 jk.2) (a jk.1 jk.2) (ha jk.1 jk.2)
  simpa [entries, Set.iUnion_singleton_eq_range, Fintype.card_prod] using family h

private noncomputable def encodeLeft {F : Type u} [Field F] {I J X S : Type} [Fintype J]
    (terms : S → Term F J J J) (A : Matrix (J × X) (J × X) (Value I F)) (s : S) :
    Matrix X X (Value I F) :=
  fun x y => ∑ a, (terms s).left a • A (a.1, x) (a.2, y)

private noncomputable def encodeRight {F : Type u} [Field F] {I J X S : Type} [Fintype J]
    (terms : S → Term F J J J) (B : Matrix (J × X) (J × X) (Value I F)) (s : S) :
    Matrix X X (Value I F) :=
  fun x y => ∑ a, (terms s).middle a • B (a.1, x) (a.2, y)

private noncomputable def decodeProduct {F : Type u} [Field F] {I J X S : Type} [Fintype S]
    (terms : S → Term F J J J) (P : S → Matrix X X (Value I F)) :
    Matrix (J × X) (J × X) (Value I F) :=
  fun ix ky => ∑ s, (terms s).right (ky.1, ix.1) • P s ix.2 ky.2

private theorem decodeProduct_correct {F : Type u} [Field F] {I J X S : Type}
    [Fintype J] [DecidableEq J] [Fintype X] [Fintype S]
    (terms : S → Term F J J J)
    (ht : ∀ a b c, ∑ s, (terms s).eval a b c = coefficient F a b c)
    (A B : Matrix (J × X) (J × X) (Value I F)) :
    decodeProduct terms (fun s => encodeLeft terms A s * encodeRight terms B s) = A * B := by
  funext ix kz x
  simp only [decodeProduct, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.mul_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [encodeLeft, encodeRight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact contract_decomposition terms ht (fun i j => A (i, ix.2) (j, y) x)
    (fun j k => B (j, y) (k, kz.2) x) ix.1 kz.1

private theorem builds_product_step {F : Type u} [Field F] {I J X : Type}
    [Fintype J] [DecidableEq J] [Fintype X] {r cost : ℕ}
    (terms : Fin r → Term F J J J)
    (ht : ∀ a b c, ∑ s, (terms s).eval a b c = coefficient F a b c)
    (ih : ∀ L M : Matrix X X (Value I F),
      Builds (entries L ∪ entries M) cost (entries (L * M)))
    (A B : Matrix (J × X) (J × X) (Value I F)) :
    Builds (entries A ∪ entries B)
      (r * cost + 6 * r * Fintype.card J ^ 2 * Fintype.card X ^ 2) (entries (A * B)) := by
  let L := encodeLeft terms A
  let M := encodeRight terms B
  let P := fun s => L s * M s
  let start := entries A ∪ entries B
  let enc := (⋃ s, entries (L s)) ∪ (⋃ s, entries (M s))
  have hL (s : Fin r) : Builds start _ (entries (L s)) :=
    builds_linear_entries (fun (_ : X) (_ : X) a => (terms s).left a)
      (fun x y a => A (a.1, x) (a.2, y))
      (fun x y a => Set.mem_union_left _ (entry A (a.1, x) (a.2, y)))
  have hM (s : Fin r) : Builds start _ (entries (M s)) :=
    builds_linear_entries (fun (_ : X) (_ : X) a => (terms s).middle a)
      (fun x y a => B (a.1, x) (a.2, y))
      (fun x y a => Set.mem_union_right _ (entry B (a.1, x) (a.2, y)))
  have hP (s : Fin r) : Builds enc cost (entries (P s)) := by
    apply mono_source (ih (L s) (M s))
    rintro f (hf | hf)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨s, hf⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨s, hf⟩)
  have hd : Builds (⋃ s, entries (P s)) _ (entries (decodeProduct terms P)) :=
    builds_linear_entries (fun (ix kz : J × X) s => (terms s).right (kz.1, ix.1))
      (fun ix kz s => P s ix.2 kz.2)
      (fun ix kz s => Set.mem_iUnion.mpr ⟨s, entry (P s) ix.2 kz.2⟩)
  have hall := seq (both (family hL) (family hM)) (seq (family hP) hd)
  rw [decodeProduct_correct terms ht A B] at hall
  convert hall using 1
  simp only [Fintype.card_prod, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_id]
  ring

private def productCost (q r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => r * productCost q r k + 6 * r * q * q ^ k

private theorem builds_powered_product {F : Type u} [Field F] {I J : Type}
    [Fintype J] [DecidableEq J] {r : ℕ} (terms : Fin r → Term F J J J)
    (ht : ∀ a b c, ∑ s, (terms s).eval a b c = coefficient F a b c)
    (k : ℕ) (A B : Matrix (PowerIndex J k) (PowerIndex J k) (Value I F)) :
    Builds (entries A ∪ entries B) (productCost (Fintype.card J ^ 2) r k)
      (entries (A * B)) := by
  induction k with
  | zero =>
    have h := one_gate .mul (Set.mem_union_left (entries B) (entry A () ()))
      (Set.mem_union_right (entries A) (entry B () ()))
    apply weaken h (Nat.le_refl _)
    rintro _ ⟨⟨⟨⟩, ⟨⟩⟩, rfl⟩
    change (∑ j : Unit, A () j * B j ()) = A () () * B () ()
    simp
  | succ k ih =>
    have h := builds_product_step terms ht ih A B
    convert h using 1
    simp only [productCost, card_powerIndex, ← pow_mul, mul_comm k 2]

private theorem productCost_bound {q r : ℕ} (hr : q < r) (k : ℕ) :
    productCost q r k + (6 * r * q) * q ^ k ≤ (1 + 6 * r * q) * r ^ k := by
  induction k with
  | zero => simp [productCost]
  | succ k ih =>
    let C := 6 * r * q
    change r * productCost q r k + C * q ^ k + C * q ^ (k + 1) ≤ (1 + C) * r ^ (k + 1)
    calc
      _ = r * productCost q r k + (C * q ^ k) * (1 + q) := by rw [pow_succ]; ring
      _ ≤ r * productCost q r k + (C * q ^ k) * r := by
        gcongr
        exact (Nat.add_comm 1 q).le.trans (Nat.succ_le_of_lt hr)
      _ = (productCost q r k + C * q ^ k) * r := by ring
      _ ≤ ((1 + C) * r ^ k) * r := Nat.mul_le_mul_right r ih
      _ = _ := by rw [pow_succ, mul_assoc]

private theorem entries_reindex {F : Type u} {I J K J' K' : Type}
    (A : Matrix J K (Value I F)) (e : J' ≃ J) (f : K' ≃ K) :
    entries (A.submatrix e f) = entries A := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact entry A (e i) (f j)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨(e.symm i, f.symm j), by simp⟩

private theorem to_circuit {F : Type u} [Field F] {I O : Type}
    (p : Tape I F) (out : O → Value I F) (hout : ∀ o, out o ∈ wires p) :
    ∃ c : ArithmeticCircuit F I O, c.size = p.size ∧ ∀ x o, c.evaluate x o = out o x := by
  choose gates hg using p.valid
  choose outputs ho using hout
  let c : ArithmeticCircuit F I O := ⟨p.size, fun i => gates i i.isLt, outputs⟩
  refine ⟨c, rfl, fun x o => ?_⟩
  have node (i : ℕ) (hi : i < p.size) : c.evaluateNode x ⟨i, hi⟩ = p.value i x := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rw [ArithmeticCircuit.evaluateNode.eq_1]
      exact (congrArg ((gates i hi).evaluate x)
        (funext fun j => ih j j.isLt (j.isLt.trans hi))).trans (hg i hi x)
  exact (congrArg ((outputs o).evaluate x) (funext fun j => node j j.isLt)).trans (ho o x)

private theorem padded_wires {F : Type u} [Field F] {I J K J' K' : Type}
    (p : Tape I F) (A : Matrix J K (Value I F)) (ha : ∀ i j, A i j ∈ wires p) :
    entries (Matrix.fromBlocks A (0 : Matrix J K' _) (0 : Matrix J' K _) 0) ⊆ wires p := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  cases i <;> cases j
  · exact ha _ _
  all_goals exact wires_const p 0

private theorem padded_product {F : Type u} [Field F] {J : Type} [Fintype J] [DecidableEq J]
    {r : ℕ} (terms : Fin r → Term F J J J)
    (ht : ∀ a b c, ∑ s, (terms s).eval a b c = coefficient F a b c)
    (hr : Fintype.card J ^ 2 < r) (k n : ℕ) (hn : n ≤ Fintype.card J ^ k) :
    ∃ c : MatrixArithmeticCircuit F n n n, IsMatrixMultiplication c ∧
      c.size ≤ (1 + 6 * r * Fintype.card J ^ 2) * r ^ k := by
  let I := (Fin n × Fin n) ⊕ (Fin n × Fin n)
  let A : Matrix (Fin n) (Fin n) (Value I F) := fun i j x => x (.inl (i, j))
  let B : Matrix (Fin n) (Fin n) (Value I F) := fun i j x => x (.inr (i, j))
  let d := Fintype.card J ^ k - n
  let A' : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) (Value I F) := Matrix.fromBlocks A 0 0 0
  let B' : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) (Value I F) := Matrix.fromBlocks B 0 0 0
  let e : PowerIndex J k ≃ Fin n ⊕ Fin d := Fintype.equivOfCardEq (by
    rw [card_powerIndex]
    simp [d, hn])
  have hbuild : Builds (entries A' ∪ entries B') (productCost (Fintype.card J ^ 2) r k)
      (entries (A' * B')) := by
    simpa only [Matrix.submatrix_mul_equiv, entries_reindex] using
      builds_powered_product terms ht k (A'.submatrix e e) (B'.submatrix e e)
  let empty : Tape I F := ⟨0, 0, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have hstart : entries A' ∪ entries B' ⊆ wires empty := Set.union_subset
    (padded_wires empty A fun i j => wires_input empty (.inl (i, j)))
    (padded_wires empty B fun i j => wires_input empty (.inr (i, j)))
  obtain ⟨p, hp, _, hout⟩ := hbuild empty hstart
  have out (ij : Fin n × Fin n) : (A * B) ij.1 ij.2 ∈ wires p := by
    have h := hout (entry (A' * B') (.inl ij.1) (.inl ij.2))
    simpa [A', B', Matrix.fromBlocks_multiply] using h
  obtain ⟨c, hs, hc⟩ := to_circuit p _ out
  have hcost := (Nat.le_add_right _ _).trans (productCost_bound hr k)
  have hp' : p.size ≤ productCost (Fintype.card J ^ 2) r k := by simpa [empty] using hp
  refine ⟨c, ?_, hs.le.trans (hp'.trans hcost)⟩
  intro L M i j
  have hh := hc (matrixInput L M) (i, j)
  rw [Matrix.mul_apply] at hh ⊢
  simpa [A, B, Finset.sum_apply, matrixInput] using hh

private theorem exponent_of_decomposition {F : Type u} [Field F] {J : Type} [Fintype J]
    [DecidableEq J] {r : ℕ} (t : Fin r → Term F J J J)
    (ht : ∀ a b c, ∑ s, (t s).eval a b c = coefficient F a b c)
    (hq : 1 < Fintype.card J) (hr : Fintype.card J ^ 2 < r) :
    squareMatrixMultiplicationCircuitExponent F ≤
      ENNReal.ofReal (Real.logb (Fintype.card J) r) := by
  let q := Fintype.card J
  let w := Real.logb q r
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hr' : (1 : ℝ) < r := by
    have h : 1 < r := (one_lt_pow₀ hq (by decide : 2 ≠ 0)).trans hr
    exact_mod_cast h
  have hw : 0 ≤ w := div_nonneg (Real.log_nonneg hr'.le) (Real.log_nonneg hq'.le)
  apply rectangularCircuitExponent_le_of_admissible
  refine ⟨zero_le_one, hw, fun ε hε =>
    ⟨(1 + 6 * (r : ℝ) * q ^ 2) * r, by positivity, 1, le_rfl, ?_⟩⟩
  intro n hn
  rw [rectangularInnerDimension_one]
  let k := Nat.log q n
  obtain ⟨c, hc, hs⟩ := padded_product t ht hr (k + 1) n
    (Nat.lt_pow_succ_log_self hq n).le
  refine ⟨c, hc, ?_⟩
  have hn' : (q : ℝ) ^ k ≤ n := by exact_mod_cast Nat.pow_log_le_self q (by omega : n ≠ 0)
  have hpow : (q : ℝ) ^ w = r :=
    Real.rpow_logb (by positivity) (ne_of_gt hq') (by positivity)
  have hrk : (r : ℝ) ^ k ≤ (n : ℝ) ^ w := calc
    _ = ((q : ℝ) ^ k) ^ w := by
      rw [← hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hn' hw
  have hsize : (c.size : ℝ) ≤ (1 + 6 * (r : ℝ) * q ^ 2) * (r : ℝ) ^ (k + 1) := by
    exact_mod_cast hs
  have hε' : (n : ℝ) ^ w ≤ (n : ℝ) ^ (w + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_add_of_nonneg_right hε.le)
  calc
    (c.size : ℝ) ≤ (1 + 6 * (r : ℝ) * q ^ 2) * (r : ℝ) ^ (k + 1) := hsize
    _ = ((1 + 6 * (r : ℝ) * q ^ 2) * r) * (r : ℝ) ^ k := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hrk.trans hε') (by positivity)

open Polynomial

private def delta {I : Type} [DecidableEq I] (i j : I) : ℕ :=
  if i = j then 1 else 0

/-- Five polynomial products for a two-by-two product with the second diagonal entry
of its left matrix set to zero, from Bini, Capovani, Lotti and Romani. -/
private noncomputable def fiveTerms {F : Type u} [Field F] (i j : Fin 3) (k l : Fin 2) :
    Fin 5 → Term F[X] (Fin 3) (Fin 2) (Fin 2) :=
  let a : Fin 3 × Fin 2 → F[X] := fun p => C (delta p (i, k) : F)
  let b : Fin 3 × Fin 2 → F[X] := fun p => C (delta p (i, l) : F)
  let c : Fin 3 × Fin 2 → F[X] := fun p => C (delta p (j, k) : F)
  let d : Fin 2 × Fin 2 → F[X] := fun p => C (delta p (k, 0) : F)
  let e : Fin 2 × Fin 2 → F[X] := fun p => C (delta p (k, 1) : F)
  let f : Fin 2 × Fin 2 → F[X] := fun p => C (delta p (l, 0) : F)
  let g : Fin 2 × Fin 2 → F[X] := fun p => C (delta p (l, 1) : F)
  let x : Fin 2 × Fin 3 → F[X] := fun p => C (delta p (0, i) : F)
  let y : Fin 2 × Fin 3 → F[X] := fun p => C (delta p (1, i) : F)
  let z : Fin 2 × Fin 3 → F[X] := fun p => C (delta p (0, j) : F)
  let w : Fin 2 × Fin 3 → F[X] := fun p => C (delta p (1, j) : F)
  let ε : F[X] := X
  ![⟨b + ε • a, e + ε • g, y⟩,
    ⟨c + ε • a, d, x + ε • z⟩,
    ⟨-b, e, x + y + ε • w⟩,
    ⟨-c, d + e + ε • f, x⟩,
    ⟨b + c, e + ε • f, x + ε • w⟩]

private def partialProduct (i j : Fin 3) (k l : Fin 2)
    (a : Fin 3 × Fin 2) (b : Fin 2 × Fin 2) (c : Fin 2 × Fin 3) : ℕ :=
  delta a (i, k) * (delta b (k, 0) * delta c (0, i) + delta b (k, 1) * delta c (1, i)) +
  delta a (i, l) * (delta b (l, 0) * delta c (0, i) + delta b (l, 1) * delta c (1, i)) +
  delta a (j, k) * (delta b (k, 0) * delta c (0, j) + delta b (k, 1) * delta c (1, j))

private theorem fiveTerms_correct {F : Type u} [Field F] (i j : Fin 3) (k l : Fin 2)
    (a : Fin 3 × Fin 2) (b : Fin 2 × Fin 2) (c : Fin 2 × Fin 3) :
    ∃ err : F[X], (∑ s, (fiveTerms i j k l s).eval a b c) =
      X * (C (partialProduct i j k l a b c : F) + X * err) := by
  refine ⟨C (delta a (i, k) : F) * C (delta b (l, 1) : F) * C (delta c (1, i) : F) +
    C (delta a (i, k) : F) * C (delta b (k, 0) : F) * C (delta c (0, j) : F) +
    (C (delta a (i, l) : F) + C (delta a (j, k) : F)) *
      C (delta b (l, 0) : F) * C (delta c (1, j) : F), ?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, fiveTerms, Matrix.cons_val_zero,
    Matrix.cons_val_succ, RankOneTrilinearTerm.eval, partialProduct, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul, map_add, map_mul]
  ring

private def Approximates {F : Type u} [Field F] {I J K S : Type}
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Fintype S]
    (d : ℕ) (t : S → Term F[X] I J K) : Prop :=
  ∀ a b c, ∃ err : F[X],
    (∑ s, (t s).eval a b c) = X ^ d * (C (coefficient F a b c) + X * err)

private abbrev Ten := Fin 5 ⊕ Fin 5

private noncomputable def rectangularTerms {F : Type u} [Field F] :
    Ten → Term F[X] (Fin 3) (Fin 2) (Fin 2) :=
  Sum.elim (fiveTerms 0 1 0 1) (fiveTerms 2 1 1 0)

private theorem partialProducts (a : Fin 3 × Fin 2) (b : Fin 2 × Fin 2) (c : Fin 2 × Fin 3) :
    partialProduct 0 1 0 1 a b c + partialProduct 2 1 1 0 a b c = coefficient ℕ a b c := by
  revert a b c
  decide

private theorem rectangularTerms_correct (F : Type u) [Field F] :
    Approximates 1 (rectangularTerms (F := F)) := by
  intro a b c
  obtain ⟨e, he⟩ := fiveTerms_correct (F := F) 0 1 0 1 a b c
  obtain ⟨f, hf⟩ := fiveTerms_correct (F := F) 2 1 1 0 a b c
  refine ⟨e + f, ?_⟩
  rw [Fintype.sum_sum_type]
  change (∑ s, (fiveTerms 0 1 0 1 s).eval a b c) +
    (∑ s, (fiveTerms 2 1 1 0 s).eval a b c) = _
  rw [he, hf, pow_one]
  rw [← mul_add, add_add_add_comm, ← map_add, ← Nat.cast_add, partialProducts, ← mul_add]
  simp [coefficient, apply_ite]

private theorem multiply_errors {F : Type u} [Field F] (p q : F[X]) (d e : ℕ)
    (a b : F) (h : ∃ f : F[X], p = X ^ d * (C a + X * f))
    (h' : ∃ g : F[X], q = X ^ e * (C b + X * g)) :
    ∃ err : F[X], p * q = X ^ (d + e) * (C (a * b) + X * err) := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, rfl⟩ := h'
  refine ⟨C a * g + C b * f + X * f * g, ?_⟩
  rw [pow_add, map_mul]
  ring

private abbrev Twelve := Fin 3 × Fin 2 × Fin 2

/-- The product of the three cyclic orientations of the rectangular decomposition. -/
private noncomputable def squareTerms {F : Type u} [Field F] :
    Ten × Ten × Ten → Term F[X] Twelve Twelve Twelve
  | (r, s, t) =>
    ⟨fun a => (rectangularTerms r).left (a.1.1, a.2.2.1) *
        (rectangularTerms s).right (a.1.2.2, a.2.1) *
        (rectangularTerms t).middle (a.1.2.1, a.2.2.2),
      fun b => (rectangularTerms r).middle (b.1.2.1, b.2.2.2) *
        (rectangularTerms s).left (b.1.1, b.2.2.1) *
        (rectangularTerms t).right (b.1.2.2, b.2.1),
      fun c => (rectangularTerms r).right (c.1.2.2, c.2.1) *
        (rectangularTerms s).middle (c.1.2.1, c.2.2.2) *
        (rectangularTerms t).left (c.1.1, c.2.2.1)⟩

private theorem squareTerms_correct (F : Type u) [Field F] :
    Approximates 3 (squareTerms (F := F)) := by
  intro a b c
  let a₀ := (a.1.1, a.2.2.1)
  let b₀ := (b.1.2.1, b.2.2.2)
  let c₀ := (c.1.2.2, c.2.1)
  let a₁ := (b.1.1, b.2.2.1)
  let b₁ := (c.1.2.1, c.2.2.2)
  let c₁ := (a.1.2.2, a.2.1)
  let a₂ := (c.1.1, c.2.2.1)
  let b₂ := (a.1.2.1, a.2.2.2)
  let c₂ := (b.1.2.2, b.2.1)
  let p (r : Ten) : F[X] := (rectangularTerms r).eval a₀ b₀ c₀
  let q (s : Ten) : F[X] := (rectangularTerms s).eval a₁ b₁ c₁
  let z (t : Ten) : F[X] := (rectangularTerms t).eval a₂ b₂ c₂
  have hsum : (∑ s, (squareTerms s).eval a b c) = (∑ r, p r) * (∑ s, q s) * (∑ t, z t) := by
    rw [Fintype.sum_prod_type, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by
      simp only [squareTerms, p, q, z, a₀, b₀, c₀, a₁, b₁, c₁, a₂, b₂, c₂,
        RankOneTrilinearTerm.eval]
      ring
  have h := multiply_errors _ _ 1 1 _ _
    (rectangularTerms_correct F a₀ b₀ c₀) (rectangularTerms_correct F a₁ b₁ c₁)
  obtain ⟨err, he⟩ := multiply_errors _ _ 2 1 _ _ h (rectangularTerms_correct F a₂ b₂ c₂)
  refine ⟨err, hsum.trans (he.trans ?_)⟩
  congr 3
  simp only [coefficient, Prod.ext_iff, a₀, b₀, c₀, a₁, b₁, c₁, a₂, b₂, c₂]
  split_ifs <;> simp_all only [zero_mul, mul_zero, one_mul] <;> tauto

private instance powerDecidableEq {J : Type} [DecidableEq J] :
    (n : ℕ) → DecidableEq (PowerIndex J n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd _ _ inferInstance (powerDecidableEq n)

private def powerTerms {R : Type u} [CommSemiring R] {J S : Type} (t : S → Term R J J J) :
    (n : ℕ) → PowerIndex S n → Term R (PowerIndex J n) (PowerIndex J n) (PowerIndex J n)
  | 0, _ => ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩
  | n + 1, (s, ss) =>
    ⟨fun a => (t s).left (a.1.1, a.2.1) * (powerTerms t n ss).left (a.1.2, a.2.2),
      fun b => (t s).middle (b.1.1, b.2.1) * (powerTerms t n ss).middle (b.1.2, b.2.2),
      fun c => (t s).right (c.1.1, c.2.1) * (powerTerms t n ss).right (c.1.2, c.2.2)⟩

private theorem powerTerms_correct {F : Type u} [Field F] {J S : Type}
    [DecidableEq J] [Fintype S] {d : ℕ} {t : S → Term F[X] J J J}
    (ht : Approximates d t) (n : ℕ) :
    Approximates (d * n) (powerTerms t n) := by
  induction n with
  | zero =>
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    exact ⟨0, by simp [powerTerms, coefficient, RankOneTrilinearTerm.eval]⟩
  | succ n ih =>
    rintro ⟨⟨i, i'⟩, ⟨j, j'⟩⟩ ⟨⟨k, k'⟩, ⟨l, l'⟩⟩ ⟨⟨p, p'⟩, ⟨q, q'⟩⟩
    have h := multiply_errors _ _ d (d * n) _ _
      (ht (i, j) (k, l) (p, q)) (ih (i', j') (k', l') (p', q'))
    obtain ⟨err, he⟩ := h
    refine ⟨err, ?_⟩
    have hcoeff :
        coefficient F ((i, i'), (j, j')) ((k, k'), (l, l')) ((p, p'), (q, q')) =
          coefficient F (i, j) (k, l) (p, q) * coefficient F (i', j') (k', l') (p', q') := by
      simp only [coefficient, Prod.ext_iff]
      split_ifs <;> simp_all only [zero_mul, mul_zero, one_mul] <;> tauto
    rw [Nat.mul_succ, add_comm (d * n), hcoeff, ← he]
    change ∑ s : S × PowerIndex S n, _ = _
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ss _ => by
      simp only [powerTerms, RankOneTrilinearTerm.eval]
      ring

private theorem coeff_three {F : Type u} [Field F] (p q r : F[X]) (d : ℕ) :
    (p * q * r).coeff d =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        if i.val + j.val ≤ d then
          p.coeff i.val * q.coeff j.val * r.coeff (d - i.val - j.val) else 0 := by
  rw [mul_assoc, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f (j : ℕ) : F := if i.val + j ≤ d then
    p.coeff i.val * q.coeff j * r.coeff (d - i.val - j) else 0
  change p.coeff i.val * (q * r).coeff (d - i.val) = ∑ j : Fin (d + 1), f j.val
  rw [Fin.sum_univ_eq_sum_range, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  dsimp only [f]
  simp_rw [mul_assoc]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (d + 1)).filter (fun j => i.val + j ≤ d) =
      Finset.range (d - i.val + 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [hf]

/-- Distribute the coefficient of degree `d` over the three factors of each product. -/
private noncomputable def exactTerms {F : Type u} [Field F] {J S : Type}
    (t : S → Term F[X] J J J) (d : ℕ) :
    S × Fin (d + 1) × Fin (d + 1) → Term F J J J
  | (s, i, j) =>
    ⟨fun a => ((t s).left a).coeff i.val,
      fun b => ((t s).middle b).coeff j.val,
      fun c => if i.val + j.val ≤ d then ((t s).right c).coeff (d - i.val - j.val) else 0⟩

private theorem exactTerms_correct {F : Type u} [Field F] {J S : Type}
    [DecidableEq J] [Fintype S] {d : ℕ} {t : S → Term F[X] J J J}
    (ht : Approximates d t) (a b c : J × J) :
    ∑ s, (exactTerms t d s).eval a b c = coefficient F a b c := by
  rcases ht a b c with ⟨err, he⟩
  have hcoeff := congrArg (fun p : F[X] => p.coeff d) he
  have hx : (X ^ d * (C (coefficient F a b c) + X * err)).coeff d = coefficient F a b c := by
    rw [mul_comm, coeff_mul_X_pow']
    simp [mul_comm X err]
  rw [hx] at hcoeff
  change (lcoeff F d) (∑ s, (t s).eval a b c) = _ at hcoeff
  rw [map_sum] at hcoeff
  change (∑ s, ((t s).eval a b c).coeff d) = _ at hcoeff
  rw [← hcoeff, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, RankOneTrilinearTerm.eval, coeff_three]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [exactTerms, RankOneTrilinearTerm.eval, mul_ite, mul_zero]

private theorem log_comparison {q r : ℕ} (hq : 1 < q) (hr : 0 < r)
    (h : r ^ 24 ≤ q ^ 67) :
    Real.logb q r ≤ (67 : ℝ) / 24 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h' : (r : ℝ) ^ 24 ≤ (q : ℝ) ^ 67 := by exact_mod_cast h
  have hh := Real.log_le_log (pow_pos hr' 24) h'
  rw [Real.log_pow, Real.log_pow] at hh
  unfold Real.logb
  rw [div_le_div_iff₀ (Real.log_pos hq') (by norm_num : (0 : ℝ) < 24)]
  norm_num at hh
  simpa only [mul_comm] using hh

private theorem bound_comparison : (67 : ℝ) / 24 ≤ Real.log 143640 / Real.log 70 := by
  have h : (70 : ℝ) ^ 67 ≤ (143640 : ℝ) ^ 24 := by
    exact_mod_cast (by decide : (70 : ℕ) ^ 67 ≤ 143640 ^ 24)
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hh
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 24) (Real.log_pos (by norm_num))]
  norm_num at hh
  simpa only [mul_comm] using hh

private theorem coefficient_bound (F : Type u) [Field F] (k : ℕ) (hk : k ≠ 0) :
    squareMatrixMultiplicationCircuitExponent F ≤
      ENNReal.ofReal (Real.logb (↑((12 : ℕ) ^ k)) (↑(1000 ^ k * (3 * k + 1) ^ 2 : ℕ))) := by
  let J := PowerIndex Twelve k
  let S := PowerIndex (Ten × Ten × Ten) k × Fin (3 * k + 1) × Fin (3 * k + 1)
  let r := Fintype.card S
  let q := Fintype.card J
  let e := Fintype.equivFin S
  let terms : S → Term F J J J := exactTerms (powerTerms squareTerms k) (3 * k)
  let t : Fin r → Term F J J J := terms ∘ e.symm
  have ht : ∀ a b c, ∑ s, (t s).eval a b c = coefficient F a b c := by
    intro a b c
    have he := Equiv.sum_comp e.symm (fun s => (terms s).eval a b c)
    exact he.trans (exactTerms_correct (powerTerms_correct (squareTerms_correct F) k) a b c)
  have hq : q = 12 ^ k := by
    change Fintype.card (PowerIndex Twelve k) = _
    rw [card_powerIndex]
    congr 1
  have hr : r = 1000 ^ k * (3 * k + 1) ^ 2 := by
    change Fintype.card (PowerIndex (Ten × Ten × Ten) k × Fin (3 * k + 1) ×
      Fin (3 * k + 1)) = _
    rw [Fintype.card_prod, card_powerIndex]
    simp [Fintype.card_prod, Fintype.card_sum, pow_two]
  have hq1 : 1 < q := by
    rw [hq]
    exact one_lt_pow₀ (by decide : 1 < (12 : ℕ)) hk
  have hqr : q ^ 2 < r := by
    rw [hq, hr, ← pow_mul, mul_comm k 2, pow_mul]
    exact (Nat.pow_lt_pow_left (by decide : 12 ^ 2 < (1000 : ℕ)) hk).trans_le
      (Nat.le_mul_of_pos_right _ (by positivity))
  have h := exponent_of_decomposition t ht hq1 hqr
  change squareMatrixMultiplicationCircuitExponent F ≤ ENNReal.ofReal (Real.logb q r) at h
  simpa only [hq, hr] using h

/-- **Pan's 1978 bound on the square exponent.** For every field $F$, the square matrix
multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le \log_{70} 143640$.

Source: C15a [P1978], Pan's `log₇₀ 143640` bound. -/
public theorem pan1978Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal (Real.log 143640 / Real.log 70)
    := by
  intro F _
  -- This tensor power makes the polynomial coefficient-extraction cost small enough
  -- to use the intermediate exponent `67 / 24`.
  let r : ℕ := 1000 ^ 600 * (3 * 600 + 1) ^ 2
  let q : ℕ := 12 ^ 600
  have hq1 : 1 < q := one_lt_pow₀ (by decide : 1 < (12 : ℕ)) (by decide)
  have hr0 : 0 < r := Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  have hle : (1000 ^ 24) ^ 25 * (1801 * 1801) ≤ (12 ^ 67 : ℕ) ^ 25 := calc
    _ ≤ ((1000 : ℕ) ^ 24) ^ 25 * 2 ^ 25 := Nat.mul_le_mul_left _ (by decide)
    _ = (2 * (1000 : ℕ) ^ 24) ^ 25 := by rw [mul_pow, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  have hR : r = (1000 ^ 24) ^ 25 * (1801 * 1801) := by
    rw [← pow_mul, ← pow_two]
  have hQ : q = (12 ^ 24) ^ 25 := by
    rw [← pow_mul]
  have hlog : Real.logb q r ≤ (67 : ℝ) / 24 := by
    apply log_comparison hq1 hr0
    rw [hR, hQ]
    refine (Nat.pow_le_pow_left hle 24).trans_eq ?_
    simp only [← pow_mul]
  have h : squareMatrixMultiplicationCircuitExponent F ≤ ENNReal.ofReal (Real.logb q r) :=
    coefficient_bound F 600 (by decide)
  exact h.trans (ENNReal.ofReal_le_ofReal (hlog.trans bound_comparison))

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
