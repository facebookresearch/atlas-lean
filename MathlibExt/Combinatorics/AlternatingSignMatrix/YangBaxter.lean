/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.List.FinRange
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.LinearCombination
public import MathlibExt.Combinatorics.AlternatingSignMatrix.Basic

@[expose] public section

namespace MathlibExt.Combinatorics.AlternatingSignMatrix

open MathlibExt.Combinatorics.AlternatingSignMatrixWanted.Combinatorics.AlternatingSignMatrix
open Matrix Polynomial
open scoped BigOperators Kronecker

/-!
# Symmetry of the partition function in the row parameters

The Yang–Baxter equation for the six-vertex weights and the train argument show that the
partition function with domain-wall boundary conditions is symmetric in the row parameters.

## Proof outline

* An alternating sign matrix is encoded by the states of the vertical edges between consecutive
  rows and of the horizontal edges inside each row; this rewrites `partitionFn` as an entry of a
  product of row transfer matrices `YangBaxter.rowMat` (`YangBaxter.partitionFn_eq_transferZ`).
* An explicit `R`-matrix intertwines the two-row column operators (`YangBaxter.rMat_mul_colPair`,
  the Yang–Baxter equation). Pushing it through a double row (the train argument) shows that two
  row transfer matrices commute after multiplication by the weight `q⁻² x - q² x'` of the
  `R`-matrix on the boundary states.
* Over a field this weight is cancelled by working in the polynomial ring `K[X]`, so all row
  transfer matrices commute, and the product of the rows does not depend on their order.

## References

* G. Kuperberg, *Another proof of the alternating-sign matrix conjecture*, Int. Math. Res. Not.
  1996, no. 3, 139–150.
* A. G. Izergin, *Partition function of the six-vertex model in a finite volume*, Sov. Phys. Dokl.
  32 (1987), 878–879.
-/

namespace YangBaxter

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Edge states and local weights -/

/-- The integer `0` or `1` encoding the state of an edge. -/
private def bz (b : Bool) : ℤ := if b then 1 else 0

private theorem bz_cases (b : Bool) : IsZeroOrOne (bz b) := by
  cases b <;> simp [bz, IsZeroOrOne]

private theorem bz_sub_cases (a b : Bool) :
    bz a - bz b = -1 ∨ bz a - bz b = 0 ∨ bz a - bz b = 1 := by
  cases a <;> cases b <;> simp [bz]

private theorem bz_decide {s : ℤ} (hs : IsZeroOrOne s) : bz (decide (s = 1)) = s := by
  rcases hs with rfl | rfl <;> simp [bz]

private theorem decide_bz (b : Bool) : decide (bz b = 1) = b := by
  cases b <;> simp [bz]

/-- The weight of a cell, as in `vertexWeight`, from its entry `a`, the state `l` of the edge on
its left and the state `t` of the edge above it. -/
private def cellWeight (q qinv x y : R) (a l t : ℤ) : R :=
  if a = 1 then (q ^ 2 - qinv ^ 2) * x
  else if a = -1 then (q ^ 2 - qinv ^ 2) * y
  else if l = t then q * x - qinv * y
  else q * y - qinv * x

private theorem vertexWeight_eq_cellWeight (q qinv x y : R) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) :
    vertexWeight q qinv x y A i j =
      cellWeight q qinv x y (A i j) (leftState A i j) (upState A i j) := rfl

/-- The local six-vertex weight of a vertex whose left, upper, right and lower edges are in the
states `h`, `u`, `h'` and `v`; it vanishes unless `h' - h = v - u`. -/
private def weight (q qinv x y : R) : Bool → Bool → Bool → Bool → R
  | false, false, true, true => (q ^ 2 - qinv ^ 2) * x
  | true, true, false, false => (q ^ 2 - qinv ^ 2) * y
  | false, false, false, false => q * x - qinv * y
  | true, true, true, true => q * x - qinv * y
  | false, true, false, true => q * y - qinv * x
  | true, false, true, false => q * y - qinv * x
  | _, _, _, _ => 0

private theorem weight_eq (q qinv x y : R) (h u h' v : Bool) :
    weight q qinv x y h u h' v =
      if bz h' - bz h = bz v - bz u then cellWeight q qinv x y (bz v - bz u) (bz h) (bz u)
      else 0 := by
  cases h <;> cases u <;> cases h' <;> cases v <;> norm_num [weight, bz, cellWeight]

private theorem map_weight {S : Type*} [CommRing S] (f : R →+* S) (q qinv x y : R)
    (h u h' v : Bool) :
    f (weight q qinv x y h u h' v) = weight (f q) (f qinv) (f x) (f y) h u h' v := by
  cases h <;> cases u <;> cases h' <;> cases v <;> simp [weight]

/-! ### Transfer matrices -/

/-- The column matrix of a vertex: its entry `(h, h')` is the weight with left state `h`, right
state `h'`, upper state `u` and lower state `v`. -/
private def colMat (q qinv x y : R) (u v : Bool) : Matrix Bool Bool R :=
  Matrix.of fun h h' => weight q qinv x y h u h' v

/-- The row transfer matrix of a row with parameter `x`: its entry `(u, v)` is the weight of the
row with upper states `u`, lower states `v`, left boundary `0` and right boundary `1`. -/
private def rowMat (q qinv x : R) {n : ℕ} (y : Fin n → R) :
    Matrix (Fin n → Bool) (Fin n → Bool) R :=
  Matrix.of fun u v => (List.ofFn fun j => colMat q qinv x (y j) (u j) (v j)).prod false true

/-- The partition function as an entry of the product of the row transfer matrices. -/
private def transferZ (q qinv : R) {n : ℕ} (x y : Fin n → R) : R :=
  (List.ofFn fun i => rowMat q qinv (x i) y).prod (fun _ => false) (fun _ => true)

/-- An entry of a product of matrices is a sum over paths. -/
private theorem list_prod_ofFn_apply {S : Type*} [Fintype S] [DecidableEq S] :
    ∀ {m : ℕ} (M : Fin m → Matrix S S R) (a b : S),
      (List.ofFn M).prod a b = ∑ p : Fin (m + 1) → S,
        if p 0 = a ∧ p (Fin.last m) = b then ∏ i : Fin m, M i (p i.castSucc) (p i.succ) else 0
  | 0, M, a, b => by
    rw [Finset.sum_eq_single (fun _ => a)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Matrix.one_apply_ne hab]
    · intro p _ hp
      rw [ite_eq_right]
      rintro ⟨h0, -⟩
      exact hp (funext fun i => by rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _, h0])
    · simp
  | m + 1, M, a, b => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [list_prod_ofFn_apply (fun i => M i.succ), Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs =>
      rw [← (Fin.consEquiv fun _ : Fin (m + 2) => S).sum_comp, Fintype.sum_prod_type,
        Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (p 0), Finset.sum_eq_single a]
    · simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, true_and,
        Fin.prod_univ_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]
      split_ifs <;> simp
    · intro s _ hs
      simp [hs]
    · simp
    · intro c _ hc
      rw [ite_eq_right, mul_zero]
      rintro ⟨h, -⟩
      exact hc h.symm
    · simp

private theorem rowMat_apply (q qinv x : R) {n : ℕ} (y : Fin n → R) (u v : Fin n → Bool) :
    rowMat q qinv x y u v = ∑ h : Fin (n + 1) → Bool,
      if h 0 = false ∧ h (Fin.last n) = true then
        ∏ j : Fin n, weight q qinv x (y j) (h j.castSucc) (u j) (h j.succ) (v j) else 0 := by
  simp only [rowMat, Matrix.of_apply, list_prod_ofFn_apply, colMat]

/-! ### Configurations and alternating sign matrices -/

/-- Edge configurations: the states of the vertical edges between consecutive rows and of the
horizontal edges inside each row. -/
private abbrev Config (n : ℕ) := (Fin (n + 1) → Fin n → Bool) × (Fin n → Fin (n + 1) → Bool)

/-- A configuration is admissible when it has domain-wall boundary conditions and the states are
conserved at every vertex. -/
private def Good {n : ℕ} (p : Config n) : Prop :=
  (p.1 0 = fun _ => false) ∧ (p.1 (Fin.last n) = fun _ => true) ∧
    (∀ i, p.2 i 0 = false ∧ p.2 i (Fin.last n) = true) ∧
    ∀ i j, bz (p.2 i j.succ) - bz (p.2 i j.castSucc) = bz (p.1 i.succ j) - bz (p.1 i.castSucc j)

private instance instDecidablePredGood {n : ℕ} : DecidablePred (Good (n := n)) := fun p => by
  unfold Good; infer_instance

/-- The weight of an edge configuration. -/
private def configWeight (q qinv : R) {n : ℕ} (x y : Fin n → R) (p : Config n) : R :=
  ∏ i : Fin n, ∏ j : Fin n, cellWeight q qinv (x i) (y j)
    (bz (p.1 i.succ j) - bz (p.1 i.castSucc j)) (bz (p.2 i j.castSucc)) (bz (p.1 i.castSucc j))

private theorem transferZ_eq_sum (q qinv : R) {n : ℕ} (x y : Fin n → R) :
    transferZ q qinv x y = ∑ p : Config n, if Good p then configWeight q qinv x y p else 0 := by
  rw [transferZ, list_prod_ofFn_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun V _ => ?_
  split_ifs with hV
  · simp only [rowMat_apply]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun H _ => ?_
    simp only [weight_eq, Fintype.prod_ite_zero]
    have hG : Good (V, H) ↔ (∀ i, H i 0 = false ∧ H i (Fin.last n) = true) ∧
        ∀ i j, bz (H i j.succ) - bz (H i j.castSucc) =
          bz (V i.succ j) - bz (V i.castSucc j) :=
      ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hV.1, hV.2, h.1, h.2⟩⟩
    rw [if_congr hG rfl rfl, ite_and]
    split_ifs with hA hB
    · simp only [configWeight]
      exact Finset.prod_congr rfl fun i _ => by simp [hB i]
    · obtain ⟨i, hi⟩ := not_forall.mp hB
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · rfl
  · exact (Finset.sum_eq_zero fun H _ => ite_eq_right fun h => hV ⟨h.1, h.2.1⟩).symm

private theorem filter_castSucc_lt_succ {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun i : Fin n => i.castSucc < k.succ) =
      insert k (Finset.univ.filter fun i : Fin n => i.castSucc < k.castSucc) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
    Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  omega

private theorem filter_le_eq {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun i : Fin n => i ≤ k) =
      Finset.univ.filter fun i : Fin n => i.castSucc < k.succ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
    Fin.val_castSucc, Fin.val_succ]
  omega

private theorem filter_lt_eq {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun i : Fin n => i < k) =
      Finset.univ.filter fun i : Fin n => i.castSucc < k.castSucc := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc]

private theorem univ_eq_filter_last (n : ℕ) :
    (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter fun i : Fin n => i.castSucc < Fin.last n := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
  exact Fin.castSucc_lt_last i

private theorem sum_filter_telescope {n : ℕ} (f : Fin (n + 1) → ℤ) (g : Fin n → ℤ)
    (hg : ∀ i, g i = f i.succ - f i.castSucc) (k : Fin (n + 1)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < k), g i = f k - f 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [filter_castSucc_lt_succ, Finset.sum_insert, ih, hg]
    · ring
    · simp

/-- The matrix of an edge configuration: each entry is the change of the vertical state. -/
private def toMat {n : ℕ} (p : Config n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => bz (p.1 i.succ j) - bz (p.1 i.castSucc j)

/-- The edge configuration of a matrix, given by its partial column and row sums. -/
private def ofMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Config n :=
  (fun k j => decide (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < k), A i j = 1),
    fun i k => decide (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.castSucc < k), A i j = 1))

private theorem colSum_toMat {n : ℕ} {p : Config n} (hp : Good p) (j : Fin n) (k : Fin (n + 1)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < k), toMat p i j = bz (p.1 k j) := by
  have := sum_filter_telescope (fun k => bz (p.1 k j)) (fun i => toMat p i j) (fun i => rfl) k
  rw [this]
  simp [hp.1, bz]

private theorem rowSum_toMat {n : ℕ} {p : Config n} (hp : Good p) (i : Fin n) (k : Fin (n + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.castSucc < k), toMat p i j = bz (p.2 i k) := by
  have := sum_filter_telescope (fun k => bz (p.2 i k)) (fun j => toMat p i j)
    (fun j => (hp.2.2.2 i j).symm) k
  rw [this]
  simp [(hp.2.2.1 i).1, bz]

private theorem isAlternatingSignMatrix_toMat {n : ℕ} {p : Config n} (hp : Good p) :
    IsAlternatingSignMatrix (toMat p) := by
  refine ⟨fun i j => bz_sub_cases _ _, fun i k => ?_, fun j k => ?_, fun i => ?_, fun j => ?_⟩
  · rw [rowPartialSum, filter_le_eq k, rowSum_toMat hp]
    exact bz_cases _
  · rw [colPartialSum, filter_le_eq k, colSum_toMat hp]
    exact bz_cases _
  · rw [univ_eq_filter_last, rowSum_toMat hp, (hp.2.2.1 i).2]
    simp [bz]
  · rw [univ_eq_filter_last, colSum_toMat hp, hp.2.1]
    simp [bz]

private theorem colSum_isZeroOrOne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsAlternatingSignMatrix A) (j : Fin n) (k : Fin (n + 1)) :
    IsZeroOrOne (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < k), A i j) := by
  cases k using Fin.cases with
  | zero => left; simp
  | succ k => rw [← filter_le_eq]; exact hA.2.2.1 j k

private theorem rowSum_isZeroOrOne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsAlternatingSignMatrix A) (i : Fin n) (k : Fin (n + 1)) :
    IsZeroOrOne (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.castSucc < k), A i j) := by
  cases k using Fin.cases with
  | zero => left; simp
  | succ k => rw [← filter_le_eq]; exact hA.2.1 i k

private theorem good_ofMat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsAlternatingSignMatrix A) :
    Good (ofMat A) := by
  refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
  · funext j
    simp [ofMat]
  · funext j
    simp only [ofMat]
    rw [← univ_eq_filter_last, hA.2.2.2.2 j]
    rfl
  · simp [ofMat]
  · simp only [ofMat]
    rw [← univ_eq_filter_last, hA.2.2.2.1 i]
    rfl
  · simp only [ofMat]
    rw [bz_decide (rowSum_isZeroOrOne hA i j.succ), bz_decide (rowSum_isZeroOrOne hA i _),
      bz_decide (colSum_isZeroOrOne hA j i.succ), bz_decide (colSum_isZeroOrOne hA j _),
      filter_castSucc_lt_succ, filter_castSucc_lt_succ, Finset.sum_insert, Finset.sum_insert]
    · ring
    · simp
    · simp

private theorem toMat_ofMat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsAlternatingSignMatrix A) :
    toMat (ofMat A) = A := by
  ext i j
  simp only [toMat, ofMat]
  rw [bz_decide (colSum_isZeroOrOne hA j i.succ), bz_decide (colSum_isZeroOrOne hA j _),
    filter_castSucc_lt_succ, Finset.sum_insert]
  · ring
  · simp

private theorem ofMat_toMat {n : ℕ} {p : Config n} (hp : Good p) : ofMat (toMat p) = p := by
  refine Prod.ext ?_ ?_
  · funext k j
    simp only [ofMat]
    rw [colSum_toMat hp]
    exact decide_bz _
  · funext i k
    simp only [ofMat]
    rw [rowSum_toMat hp]
    exact decide_bz _

/-- Admissible edge configurations correspond to alternating sign matrices. -/
private def asmEquiv {n : ℕ} : {p : Config n // Good p} ≃ ASMatrix n where
  toFun p := ⟨toMat p.1, isAlternatingSignMatrix_toMat p.2⟩
  invFun A := ⟨ofMat A.1, good_ofMat A.2⟩
  left_inv p := Subtype.ext (ofMat_toMat p.2)
  right_inv A := Subtype.ext (toMat_ofMat A.2)

private theorem configWeight_eq (q qinv : R) {n : ℕ} (x y : Fin n → R) {p : Config n}
    (hp : Good p) :
    configWeight q qinv x y p = ∏ i, ∏ j, vertexWeight q qinv (x i) (y j) (toMat p) i j := by
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  have hl : leftState (toMat p) i j = bz (p.2 i j.castSucc) := by
    rw [leftState, filter_lt_eq j]
    exact rowSum_toMat hp i j.castSucc
  have hu : upState (toMat p) i j = bz (p.1 i.castSucc j) := by
    rw [upState, filter_lt_eq i]
    exact colSum_toMat hp j i.castSucc
  rw [vertexWeight_eq_cellWeight, hl, hu]
  rfl

/-- The partition function is the corresponding entry of the product of the row transfer
matrices. -/
private theorem partitionFn_eq_transferZ (q qinv : R) {n : ℕ} (x y : Fin n → R) :
    partitionFn q qinv x y = transferZ q qinv x y := by
  rw [transferZ_eq_sum, ← Finset.sum_filter,
    Finset.sum_subtype (p := Good) (F := inferInstance) _ (fun p => by simp), partitionFn]
  symm
  exact Fintype.sum_equiv asmEquiv _ _ fun p => configWeight_eq q qinv x y p.2

/-! ### The Yang–Baxter equation and the train argument -/

/-- The two-row column operator: the column matrices of two stacked vertices with parameters `x`
(upper) and `x'` (lower), summed over the state of the vertical edge between them. -/
private def colPair (q qinv x x' y : R) (u w : Bool) : Matrix (Bool × Bool) (Bool × Bool) R :=
  ∑ c : Bool, colMat q qinv x y u c ⊗ₖ colMat q qinv x' y c w

/-- The `R`-matrix of the six-vertex weights. -/
private def rMat (q qinv x x' : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  Matrix.of fun a b =>
    match a, b with
    | (false, false), (false, false) => qinv ^ 2 * x - q ^ 2 * x'
    | (true, true), (true, true) => qinv ^ 2 * x - q ^ 2 * x'
    | (false, true), (false, true) => -((q ^ 2 - qinv ^ 2) * x')
    | (true, false), (true, false) => -((q ^ 2 - qinv ^ 2) * x)
    | (false, true), (true, false) => q ^ 2 * qinv ^ 2 * (x' - x)
    | (true, false), (false, true) => q ^ 2 * qinv ^ 2 * (x' - x)
    | _, _ => 0

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
-- The proof splits into 64 component identities, one per choice of the edge states `u`, `w`,
-- `a₁`, `a₂`, `b₁`, `b₂`, each closed by one shared `simp only` call and then `ring1` or a
-- `linear_combination`. Normalizing all 64 polynomial identities in one declaration needs more
-- than the default heartbeats, and `linter.unusedSimpArgs` (disabled above) misreports the lemmas
-- of the shared call, each of which only some of the 64 goals use.
/-- The Yang–Baxter equation for the six-vertex weights. -/
private theorem rMat_mul_colPair (q qinv x x' y : R) (hq : q * qinv = 1) (u w : Bool) :
    rMat q qinv x x' * colPair q qinv x x' y u w =
      colPair q qinv x' x y u w * rMat q qinv x x' := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  cases u <;> cases w <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, colPair, colMat, rMat,
      Matrix.of_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.kronecker,
      Matrix.kroneckerMap_apply, weight, mul_zero, zero_mul, add_zero, zero_add] <;>
    first
    | ring1
    | linear_combination (-q * qinv * x' * (q - qinv) * (q + qinv) * (x - x') *
        (-q * y + qinv * x)) * hq
    | linear_combination (-q * qinv * x * (q - qinv) * (q + qinv) * (x - x') *
        (-q * x' + qinv * y)) * hq
    | linear_combination (-q * qinv * y * (q - qinv) * (q + qinv) * (x - x') *
        (-q * x' + qinv * y)) * hq
    | linear_combination (-q * qinv * y * (q - qinv) * (q + qinv) * (x - x') *
        (-q * y + qinv * x)) * hq
    | linear_combination (-x' * y * (q - qinv) ^ 2 * (q + qinv) ^ 2 * (x - x') *
        (q * qinv + 1)) * hq
    | linear_combination (-x * y * (q - qinv) ^ 2 * (q + qinv) ^ 2 * (x - x') *
        (q * qinv + 1)) * hq
    | linear_combination (q * qinv * x' * (q - qinv) * (q + qinv) * (x - x') *
        (-q * y + qinv * x)) * hq
    | linear_combination (q * qinv * x * (q - qinv) * (q + qinv) * (x - x') *
        (-q * x' + qinv * y)) * hq
    | linear_combination (q * qinv * y * (q - qinv) * (q + qinv) * (x - x') *
        (-q * x' + qinv * y)) * hq
    | linear_combination (q * qinv * y * (q - qinv) * (q + qinv) * (x - x') *
        (-q * y + qinv * x)) * hq
    | linear_combination (x' * y * (q - qinv) ^ 2 * (q + qinv) ^ 2 * (x - x') *
        (q * qinv + 1)) * hq
    | linear_combination (x * y * (q - qinv) ^ 2 * (q + qinv) ^ 2 * (x - x') *
        (q * qinv + 1)) * hq

private theorem mul_list_prod_ofFn_of_intertwine {M : Type*} [Monoid M] (r : M) :
    ∀ {m : ℕ} (A B : Fin m → M), (∀ j, r * A j = B j * r) →
      r * (List.ofFn A).prod = (List.ofFn B).prod * r
  | 0, A, B, _ => by simp
  | m + 1, A, B, h => by
    simp only [List.ofFn_succ, List.prod_cons]
    rw [← mul_assoc, h 0, mul_assoc,
      mul_list_prod_ofFn_of_intertwine r (fun i => A i.succ) (fun i => B i.succ)
        (fun j => h j.succ), mul_assoc]

private theorem list_prod_ofFn_kronecker {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T]
    [DecidableEq T] :
    ∀ {m : ℕ} (A : Fin m → Matrix S S R) (B : Fin m → Matrix T T R),
      (List.ofFn A).prod ⊗ₖ (List.ofFn B).prod = (List.ofFn fun j => A j ⊗ₖ B j).prod
  | 0, A, B => by simp
  | m + 1, A, B => by
    simp only [List.ofFn_succ, List.prod_cons]
    rw [Matrix.mul_kronecker_mul, list_prod_ofFn_kronecker]

private theorem list_prod_ofFn_sum {M : Type*} [Semiring M] {C : Type*} [Fintype C] :
    ∀ {m : ℕ} (f : Fin m → C → M),
      (List.ofFn fun j => ∑ c, f j c).prod = ∑ v : Fin m → C, (List.ofFn fun j => f j (v j)).prod
  | 0, f => by simp
  | m + 1, f => by
    simp only [List.ofFn_succ, List.prod_cons]
    rw [list_prod_ofFn_sum (fun j => f j.succ), Finset.sum_mul_sum,
      ← (Fin.consEquiv fun _ : Fin (m + 1) => C).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

private theorem rowMat_mul_apply (q qinv x x' : R) {n : ℕ} (y : Fin n → R) (u w : Fin n → Bool) :
    (rowMat q qinv x y * rowMat q qinv x' y) u w =
      (List.ofFn fun j => colPair q qinv x x' (y j) (u j) (w j)).prod (false, false)
        (true, true) := by
  simp only [Matrix.mul_apply, rowMat, Matrix.of_apply, colPair]
  rw [list_prod_ofFn_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← list_prod_ofFn_kronecker, Matrix.kronecker_apply]

/-- **The train argument.** Two row transfer matrices commute up to the boundary weight of the
`R`-matrix. -/
private theorem rowMat_mul_comm_apply (q qinv x x' : R) (hq : q * qinv = 1) {n : ℕ} (y : Fin n → R)
    (u w : Fin n → Bool) :
    (qinv ^ 2 * x - q ^ 2 * x') * (rowMat q qinv x y * rowMat q qinv x' y) u w =
      (qinv ^ 2 * x - q ^ 2 * x') * (rowMat q qinv x' y * rowMat q qinv x y) u w := by
  rw [rowMat_mul_apply, rowMat_mul_apply]
  have h := congrFun (congrFun (mul_list_prod_ofFn_of_intertwine (rMat q qinv x x')
    (fun j => colPair q qinv x x' (y j) (u j) (w j))
    (fun j => colPair q qinv x' x (y j) (u j) (w j))
    (fun j => rMat_mul_colPair q qinv x x' (y j) hq (u j) (w j))) (false, false)) (true, true)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, rMat, Matrix.of_apply,
    mul_zero, zero_mul, add_zero, zero_add] at h
  rw [h, mul_comm]

private theorem rowMat_map {S : Type*} [CommRing S] (f : R →+* S) (q qinv x : R) {n : ℕ}
    (y : Fin n → R) :
    (rowMat q qinv x y).map f = rowMat (f q) (f qinv) (f x) (fun j => f (y j)) := by
  ext u v
  have hL : ∀ j, f.mapMatrix (colMat q qinv x (y j) (u j) (v j)) =
      colMat (f q) (f qinv) (f x) (f (y j)) (u j) (v j) := by
    intro j
    ext h h'
    simp [colMat, map_weight]
  have : f ((List.ofFn fun j => colMat q qinv x (y j) (u j) (v j)).prod false true) =
      (f.mapMatrix (List.ofFn fun j => colMat q qinv x (y j) (u j) (v j)).prod) false true :=
    rfl
  simp only [Matrix.map_apply, rowMat, Matrix.of_apply]
  rw [this, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, hL]

end CommRing

/-- Over a field, any two row transfer matrices commute. -/
private theorem rowMat_commute {K : Type*} [CommRing K] [IsDomain K] (q qinv : K)
    (hq : q * qinv = 1) {n : ℕ} (y : Fin n → K) (x x' : K) :
    Commute (rowMat q qinv x y) (rowMat q qinv x' y) := by
  have hqP : C q * C qinv = (1 : K[X]) := by rw [← C_mul, hq, C_1]
  have ha : (C qinv ^ 2 * X - C q ^ 2 * C x' : K[X]) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    have h1 := congrArg (Polynomial.eval 1) h
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at h0 h1
    have h2 : qinv ^ 2 = 0 := by linear_combination h1 - h0
    rw [(pow_eq_zero_iff two_ne_zero).mp h2, mul_zero] at hq
    exact zero_ne_one hq
  have hP : rowMat (C q) (C qinv) X (fun j => C (y j)) * rowMat (C q) (C qinv) (C x')
      (fun j => C (y j)) = rowMat (C q) (C qinv) (C x') (fun j => C (y j)) *
        rowMat (C q) (C qinv) X (fun j => C (y j)) := by
    refine Matrix.ext fun u w => ?_
    exact mul_left_cancel₀ ha (rowMat_mul_comm_apply _ _ _ _ hqP _ u w)
  have := congrArg (fun M => M.map (Polynomial.evalRingHom x)) hP
  rw [Matrix.map_mul, Matrix.map_mul, rowMat_map, rowMat_map] at this
  simp only [coe_evalRingHom, eval_C, eval_X] at this
  exact this

end YangBaxter

open YangBaxter in
/-- **Symmetry in the row parameters.** For an integral domain $K$, elements $q, \bar q \in K$
with $q \bar q = 1$, row and column parameters $x, y \in K^n$ and a permutation $\sigma$ of
$\{0, \dots, n-1\}$, the partition function satisfies
$Z_n(q, \bar q; x \circ \sigma; y) = Z_n(q, \bar q; x; y)$.

Source: A. G. Izergin, *Partition function of the six-vertex model in a finite volume*, Sov.
Phys. Dokl. 32 (1987), 878–879; G. Kuperberg, *Another proof of the alternating-sign matrix
conjecture*, Int. Math. Res. Not. 1996, no. 3, 139–150. -/
theorem partitionFn_comp_perm {K : Type*} [CommRing K] [IsDomain K] (q qinv : K)
    (hq : q * qinv = 1) {n : ℕ} (x y : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    partitionFn q qinv (x ∘ σ) y = partitionFn q qinv x y := by
  have key : (List.ofFn fun i => rowMat q qinv ((x ∘ σ) i) y).prod =
      (List.ofFn fun i => rowMat q qinv (x i) y).prod := by
    have hperm : List.Perm (List.ofFn fun i => rowMat q qinv ((x ∘ σ) i) y)
        (List.ofFn fun i => rowMat q qinv (x i) y) :=
      Equiv.Perm.ofFn_comp_perm σ (fun i => rowMat q qinv (x i) y)
    refine hperm.prod_eq' (List.pairwise_of_forall_mem_list ?_)
    intro a ha b hb
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hb
    exact rowMat_commute q qinv hq y _ _
  rw [partitionFn_eq_transferZ, partitionFn_eq_transferZ, transferZ, transferZ, key]

end MathlibExt.Combinatorics.AlternatingSignMatrix
