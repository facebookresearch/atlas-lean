/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.CircuitMatrix
public import CSLibExt.Computability.Complexity.QuantumGates.QFTCircuit
public import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Finite unitary circuits

Import `CSLibExt.Computability.Complexity.QuantumGates.UnitaryCircuit` and open
`Cslib.Complexity.Classes`. A circuit is a chronological list of Mathlib unitaries. For example,
`(UnitaryCircuit.hadamardOn (n := 2) 0).andThen (UnitaryCircuit.cnot 0 1)` prepares a Bell pair
from `|00⟩`. `andThen C D` executes `C` then `D`, so on column vectors it multiplies as `D * C`.
Wire `0` is least significant; `parallel C D` places `C` on the low `n` wires and `D` on the high
`m` wires under Atlas's `qubitSplit n m` convention.

Wire lists are embeddings `Fin k ↪ Fin n`: the order specifies the local bit numbers, and the
embedding proves distinctness. For runtime wire numbers use `ofList?`, not a numeral cast to
`Fin n` (which reduces modulo `n`). `ofGate` accepts any new certified complex unitary without
changing the evaluator. `parallel`, `place`, `permute`, `rename`, and `controlled` each package
their result as one full-register gate; they preserve the stated operator, not a decomposition or
gate count. Nothing identifies two operators merely because they differ by a global phase.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Chapter 4.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

set_option autoImplicit false

/-- A chronological list of certified unitary gates on an `n`-qubit register. -/
abbrev UnitaryCircuit (n : ℕ) := List (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)

namespace UnitaryCircuit

open QuantumGates
open scoped Matrix Kronecker

variable {n k m : ℕ}

/-- The exact unitary of `C` on `n` qubits, with the first gate rightmost. -/
noncomputable def eval (C : UnitaryCircuit n) : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  C.reverse.prod

/-- The complex `2^n × 2^n` matrix denotation of `C`, in the same basis as `circuitMatrix`. -/
noncomputable def matrix (C : UnitaryCircuit n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  C.eval.val

/-- Construct a one-gate circuit from any certified complex unitary, with no entry restriction. -/
def ofGate (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) : UnitaryCircuit n := [U]

/-- The empty (identity) circuit on `n` wires, including `n = 0`. -/
def skip (n : ℕ) : UnitaryCircuit n := []

/-- Sequential composition executing `C` first and `D` second. -/
def andThen (C D : UnitaryCircuit n) : UnitaryCircuit n := List.append C D

/-- Adjoint circuit obtained by reversing the gate list and inverting each unitary gate. -/
noncomputable def adjoint (C : UnitaryCircuit n) : UnitaryCircuit n := C.reverse.map (·⁻¹)

@[simp] theorem matrix_ofGate (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    (ofGate U).matrix = U.val := by simp [matrix, eval, ofGate]

@[simp] theorem matrix_skip : (skip n).matrix = 1 := rfl

/-- Sequential composition multiplies matrices with the second circuit on the left. -/
@[simp] theorem matrix_andThen (C D : UnitaryCircuit n) :
    (C.andThen D).matrix = D.matrix * C.matrix := by
  apply congrArg Subtype.val (a₁ := (C.andThen D).eval) (a₂ := D.eval * C.eval)
  change (C ++ D).reverse.prod = D.reverse.prod * C.reverse.prod
  rw [List.reverse_append, List.prod_append]

/-- The matrix of `C.adjoint` is the conjugate transpose `C.matrixᴴ`. -/
@[simp] theorem matrix_adjoint (C : UnitaryCircuit n) : (C.adjoint).matrix = C.matrixᴴ := by
  change ((C.reverse.map (·⁻¹)).reverse.prod).val = (C.reverse.prod⁻¹).val
  rw [← List.prod_inv_reverse]

/-- Every circuit denotes a unitary matrix on `Fin (2 ^ n)`. -/
theorem matrix_mem_unitaryGroup (C : UnitaryCircuit n) :
    C.matrix ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := C.eval.property

/-- Parallel composition `C ⊗ D`, reindexed by `qubitSplit n m` with `C` on the low `n` wires. -/
noncomputable def parallel (C : UnitaryCircuit n) (D : UnitaryCircuit m) : UnitaryCircuit (n + m) :=
  ofGate ⟨(Matrix.reindex (qubitSplit n m) (qubitSplit n m)) (C.matrix ⊗ₖ D.matrix),
    Matrix.submatrix_equiv_mem_unitary.mpr (Matrix.kronecker_mem_unitary C.eval.2 D.eval.2)⟩

/-- Operator equality for parallel composition as a reindexed Kronecker product. -/
@[simp] theorem matrix_parallel (C : UnitaryCircuit n) (D : UnitaryCircuit m) :
    (C.parallel D).matrix = Matrix.reindex (qubitSplit n m) (qubitSplit n m)
      (C.matrix ⊗ₖ D.matrix) := matrix_ofGate _

/-- Entrywise parallel action under `qubitSplit n m`, with the first factor on the low register. -/
theorem matrix_parallel_apply (C : UnitaryCircuit n) (D : UnitaryCircuit m)
    (a b : Fin (2 ^ n)) (x y : Fin (2 ^ m)) :
    (C.parallel D).matrix (qubitSplit n m (a, x)) (qubitSplit n m (b, y)) =
      C.matrix a b * D.matrix x y := by simp [Matrix.reindex_apply]

/-- Parallel composition acts componentwise on Atlas's `tensorProd` state vectors. -/
theorem matrix_parallel_mulVec_tensorProd (C : UnitaryCircuit n) (D : UnitaryCircuit m)
    (φ : Fin (2 ^ n) → ℂ) (χ : Fin (2 ^ m) → ℂ) :
    (C.parallel D).matrix *ᵥ tensorProd φ χ = tensorProd (C.matrix *ᵥ φ) (D.matrix *ᵥ χ) := by
  funext u
  obtain ⟨⟨a, x⟩, rfl⟩ := (qubitSplit n m).surjective u
  rw [tensorProd_qubitSplit, Matrix.mulVec, dotProduct, ← Equiv.sum_comp (qubitSplit n m),
    Fintype.sum_prod_type]
  simp only [matrix_parallel_apply, tensorProd_qubitSplit, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Checked embedding from a list of wire indices, returning `none` on repetition or any wire
`≥ n`. -/
def ofList? (n : ℕ) (w : List ℕ) : Option (Fin w.length ↪ Fin n) :=
  if h : w.Nodup ∧ ∀ i : Fin w.length, w.get i < n then
    some ⟨fun i => ⟨w.get i, h.2 i⟩, fun _ _ he =>
      List.nodup_iff_injective_get.mp h.1 (congrArg Fin.val he)⟩
  else none

/-- Local `k`-qubit basis index extracted from `s` in embedding order: local bit `i` is global bit
`w i`. -/
def localIndex (w : Fin k ↪ Fin n) (s : Fin (2 ^ n)) : Fin (2 ^ k) :=
  finFunctionFinEquiv fun i => finFunctionFinEquiv.symm s (w i)

/-- The typed local view agrees with `relabelView k π` whenever `π i = w i` for all `i : Fin k`. -/
theorem localIndex_eq_relabelView (w : Fin k ↪ Fin n) (π : ℕ → ℕ)
    (hw : ∀ i : Fin k, π i = w i) (s : Fin (2 ^ n)) :
    localIndex w s = relabelView k π s := by
  apply congrArg finFunctionFinEquiv
  funext i
  rw [hw]
  exact Fin.ext (finFunctionFinEquiv_symm_apply_val s (w i))

/-- Equivalence decomposing a global basis index into its ordered local index and spectator bits. -/
noncomputable def splitWires (w : Fin k ↪ Fin n) :
    Fin (2 ^ n) ≃ Fin (2 ^ k) × ({p : Fin n // p ∉ Set.range w} → Fin 2) := by
  classical
  let e := Equiv.ofInjective w w.injective
  exact finFunctionFinEquiv.symm.trans <|
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range w) (fun _ => Fin 2)).trans <|
      ((e.symm.arrowCongr (Equiv.refl (Fin 2))).trans finFunctionFinEquiv).prodCongr
        (Equiv.refl _)

/-- Place a `k`-qubit unitary `U` on the ordered distinct wires `w : Fin k ↪ Fin n`, acting as the
identity on all spectator wires. -/
noncomputable def place (w : Fin k ↪ Fin n) (U : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) :
    UnitaryCircuit n := by
  classical
  let e := splitWires w
  exact ofGate ⟨(U.val ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix e e,
    Matrix.submatrix_equiv_mem_unitary.mpr (Matrix.kronecker_mem_unitary U.2 (Submonoid.one_mem _))⟩

/-- Entrywise characterization of `place w U`: `U` on the selected local bits when every spectator
bit agrees, and `0` otherwise. -/
theorem matrix_place_apply (w : Fin k ↪ Fin n) (U : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ)
    (s t : Fin (2 ^ n)) : (place w U).matrix s t =
      if ∀ p : Fin n, p ∉ Set.range w → finFunctionFinEquiv.symm s p = finFunctionFinEquiv.symm t p
      then U.val (localIndex w s) (localIndex w t) else 0 := by
  classical
  rw [place, matrix_ofGate]
  change U.val (localIndex w s) (localIndex w t) *
    (1 : Matrix _ _ ℂ) ((splitWires w s).2) ((splitWires w t).2) = _
  have eqv : (splitWires w s).2 = (splitWires w t).2 ↔
      ∀ p : Fin n, p ∉ Set.range w → finFunctionFinEquiv.symm s p = finFunctionFinEquiv.symm t p :=
    ⟨fun h p hp => congrFun h ⟨p, hp⟩, fun h => funext fun p => h p p.2⟩
  simp [Matrix.one_apply, eqv]

/-- Basis permutation moving bit `p` to position `σ p` in each computational basis index. -/
def basisPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 ^ n)) :=
  finFunctionFinEquiv.symm.trans ((σ.arrowCongr (Equiv.refl _)).trans finFunctionFinEquiv)

/-- Bit `σ p` of `basisPerm σ s` equals bit `p` of `s`. -/
theorem basisPerm_bit (σ : Equiv.Perm (Fin n)) (s : Fin (2 ^ n)) (p : Fin n) :
    finFunctionFinEquiv.symm (basisPerm σ s) (σ p) = finFunctionFinEquiv.symm s p := by
  simp [basisPerm, Equiv.arrowCongr]

/-- Wire permutation circuit sending computational basis ket `|s⟩` to `|basisPerm σ s⟩`. -/
noncomputable def permute (σ : Equiv.Perm (Fin n)) : UnitaryCircuit n :=
  ofGate ⟨((basisPerm σ)⁻¹).permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩

/-- Action of `permute σ` on a computational basis ket. -/
theorem permute_basis (σ : Equiv.Perm (Fin n)) (s : Fin (2 ^ n)) :
    (permute σ).matrix *ᵥ Pi.single s 1 = Pi.single (basisPerm σ s) 1 := by
  funext t
  rw [permute, matrix_ofGate, Matrix.mulVec_single_one, Matrix.col_apply]
  change ((basisPerm σ)⁻¹).toPEquiv.toMatrix t s = _
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, Pi.single_apply]
  simp only [Equiv.Perm.coe_inv, Equiv.eq_symm_apply, eq_comm]

/-- Conjugate the circuit's operator by the basis permutation of `σ`, packaging the result as one
full-register gate. -/
noncomputable def rename (C : UnitaryCircuit n) (σ : Equiv.Perm (Fin n)) : UnitaryCircuit n :=
  ofGate ⟨Matrix.reindex (basisPerm σ) (basisPerm σ) C.matrix,
    Matrix.submatrix_equiv_mem_unitary.mpr C.eval.2⟩

@[simp] theorem matrix_rename (C : UnitaryCircuit n) (σ : Equiv.Perm (Fin n)) :
    (C.rename σ).matrix = Matrix.reindex (basisPerm σ) (basisPerm σ) C.matrix := matrix_ofGate _

/-- Operator equality: renaming wires conjugates the matrix by `permute σ`. -/
theorem matrix_rename_conj (C : UnitaryCircuit n) (σ : Equiv.Perm (Fin n)) :
    (C.rename σ).matrix = (permute σ).matrix * C.matrix * (permute σ).matrixᴴ := by
  rw [matrix_rename, permute, matrix_ofGate, Matrix.conjTranspose_permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- Equivariance of gate placement: renaming `place w U` by `σ` equals placing `U` on
`w.trans σ.toEmbedding`, preserving the local gate even when `σ` reverses wire order. -/
theorem rename_place (σ : Equiv.Perm (Fin n)) (w : Fin k ↪ Fin n)
    (U : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) :
    ((place w U).rename σ).matrix = (place (w.trans σ.toEmbedding) U).matrix := by
  ext s t
  obtain ⟨s, rfl⟩ := (basisPerm σ).surjective s
  obtain ⟨t, rfl⟩ := (basisPerm σ).surjective t
  let w' := w.trans σ.toEmbedding
  have view (v : Fin (2 ^ n)) : localIndex w' (basisPerm σ v) = localIndex w v := by
    apply congrArg finFunctionFinEquiv
    funext i
    exact basisPerm_bit σ v (w i)
  have ran (p : Fin n) : σ p ∈ Set.range w' ↔ p ∈ Set.range w := by
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, σ.injective hi⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  have agree : (∀ p : Fin n, p ∉ Set.range w →
        finFunctionFinEquiv.symm s p = finFunctionFinEquiv.symm t p) ↔
      ∀ p : Fin n, p ∉ Set.range w' → finFunctionFinEquiv.symm (basisPerm σ s) p =
        finFunctionFinEquiv.symm (basisPerm σ t) p := by
    constructor
    · intro h p; obtain ⟨p, rfl⟩ := σ.surjective p
      simpa only [ran, basisPerm_bit] using h p
    · intro h p; simpa only [ran, basisPerm_bit] using h (σ p)
  simp only [matrix_rename, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    matrix_place_apply, ← agree, view, w']

/-- Import any list of gates equipped with a certified unitary matrix per gate, preserving
chronological order. -/
noncomputable def ofList {α : Type*} (gs : List α) (M : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (h : ∀ g ∈ gs, M g ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) : UnitaryCircuit n :=
  gs.attach.map fun g => ⟨M g.val, h g.val g.property⟩

/-- Agreement of `ofList` with left-multiplying chronological matrix folds. -/
theorem matrix_ofList {α : Type*} (gs : List α) (M : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (h : ∀ g ∈ gs, M g ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    (ofList gs M h).matrix = gs.foldl (fun A g => M g * A) 1 := by
  unfold matrix eval ofList
  rw [Submonoid.coe_list_prod, List.map_reverse, List.map_map]
  change (gs.attach.map (fun g => M g.val)).reverse.prod = _
  rw [List.attach_map_val, ← List.map_reverse, List.prod_eq_foldr, List.foldr_map,
    List.foldr_eq_foldl_reverse, List.reverse_reverse]

/-- Exact import of a well-formed legacy `QGate` list on `n` qubits, preserving its
Gaussian-rational gate matrices. -/
noncomputable def ofLegacy (gs : List QGate) (h : ∀ g ∈ gs, QGateWellFormed n g) :
    UnitaryCircuit n := ofList gs (gateMatrix n) fun g hg => gateMatrix_mem_unitaryGroup (h g hg)

/-- Exact matrix agreement between `ofLegacy` and Atlas's `circuitMatrix` on every well-formed
legacy gate list. -/
@[simp] theorem matrix_ofLegacy (gs : List QGate) (h : ∀ g ∈ gs, QGateWellFormed n g) :
    (ofLegacy gs h).matrix = circuitMatrix n gs := matrix_ofList _ _ _

/-- The mathematical Hadamard gate on wire `p < n` (distinct from the Gaussian-rational `omegaH`
representative). -/
noncomputable def hadamardOn (p : ℕ) (hp : p < n := by omega) : UnitaryCircuit n :=
  ofGate ⟨singleQubitGate n p hadamard,
    singleQubitGate_mem_unitaryGroup hp hadamard_mem_unitaryGroup⟩

/-- Placing a one-qubit unitary on `w : Fin 1 ↪ Fin n` agrees with Atlas's `singleQubitGate`,
without requiring a dummy second wire. -/
theorem place_one (w : Fin 1 ↪ Fin n) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    (place (k := 1) w U).matrix = singleQubitGate n (w 0) U.val := by
  ext s t
  rw [matrix_place_apply]
  have bit (i : Fin n) (v : Fin (2 ^ n)) : finFunctionFinEquiv.symm v i = qBit i v.val :=
    Fin.ext (finFunctionFinEquiv_symm_apply_val v i)
  have localEq (v : Fin (2 ^ n)) : localIndex w v = qBit (w 0) v.val := by
    apply Fin.ext
    exact (finFunctionFinEquiv_apply (fun i : Fin 1 => finFunctionFinEquiv.symm v (w i))).trans
      (by simp [bit])
  have spec (p : Fin n) : p ∈ Set.range w ↔ p.val = (w 0).val := by
    simp [Set.mem_range, Fin.exists_fin_one, Fin.val_eq_val, eq_comm]
  simp only [singleQubitGate, Matrix.of_apply, localEq, spec, bit]

/-- Pauli `X` on wire `p < n`, including on a one-wire register. -/
noncomputable def x (p : ℕ) (hp : p < n := by omega) : UnitaryCircuit n :=
  ofGate ⟨singleQubitGate n p (complexOfGRatMatrix xGate),
    singleQubitGate_mem_unitaryGroup hp (Matrix.mem_unitaryGroup_iff'.mpr xGate_unitary)⟩

/-- Controlled NOT on distinct wires `c, t < n`, with control `c` and target `t`. -/
noncomputable def cnot (c t : ℕ) (hne : c ≠ t := by omega) (hc : c < n := by omega)
    (ht : t < n := by omega) : UnitaryCircuit n :=
  ofGate ⟨gateMatrix n (controlledGate xGate c t),
    gateMatrix_mem_unitaryGroup (controlledGate_wellFormed xGate xGate_unitary hne hc ht)⟩

/-- Swap of distinct wires `p, q < n`, independent of whether `p < q` or `q < p`. -/
noncomputable def swap (p q : ℕ) (hne : p ≠ q := by omega) (hp : p < n := by omega)
    (hq : q < n := by omega) : UnitaryCircuit n :=
  ofGate ⟨gateMatrix n (min p q, max p q, swapEntries),
    gateMatrix_mem_unitaryGroup (qGateWellFormed_swap (by omega) (by omega))⟩

/-- Swapping `p` and `q` equals swapping `q` and `p` for distinct wires `p, q < n`. -/
theorem swap_comm (p q : ℕ) (hne : p ≠ q) (hp : p < n) (hq : q < n) :
    swap p q hne hp hq = swap q p hne.symm hq hp := by simp only [swap, min_comm q p, max_comm q p]

/-- Swapping distinct wires `p, q < n` has the same operator as `permute` of their transposition. -/
theorem matrix_swap_eq_permute (p q : ℕ) (hne : p ≠ q) (hp : p < n) (hq : q < n) :
    (swap p q hne hp hq).matrix = (permute (Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩)).matrix := by
  have hlt : min p q < max p q := by omega
  have hmax : max p q < n := by omega
  have hmin : min p q < n := lt_trans hlt hmax
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩
  have hbit (i : Fin n) (v : Fin (2 ^ n)) : finFunctionFinEquiv.symm v i = qBit i v.val :=
    Fin.ext (finFunctionFinEquiv_symm_apply_val v i)
  have hinv (v : Fin (2 ^ n)) :
      setQBit n (min p q) (qBit (max p q) v.val)
        (setQBit n (max p q) (qBit (min p q) v.val) v) = basisPerm σ v := by
    apply fin_eq_of_qBit_eq
    intro k hk
    let fk : Fin n := ⟨k, hk⟩
    have hσk : qBit k (basisPerm σ v).val = qBit (σ fk).val v.val := by
      have h1 := hbit fk (basisPerm σ v)
      have h2 := basisPerm_bit σ v (σ fk)
      rw [Equiv.swap_apply_self] at h2
      rw [← h1, h2, hbit]
    rw [hσk]
    by_cases hkm : k = min p q
    · rw [hkm, qBit_setQBit_self hmin]
      have hfk : (σ ⟨min p q, hmin⟩).val = max p q := by
        dsimp only [σ]
        rcases lt_or_gt_of_ne hne with h | h
        · rw [show (⟨min p q, hmin⟩ : Fin n) = ⟨p, hp⟩ from Fin.ext (min_eq_left h.le),
            Equiv.swap_apply_left, max_eq_right h.le]
        · rw [show (⟨min p q, hmin⟩ : Fin n) = ⟨q, hq⟩ from Fin.ext (min_eq_right h.le),
            Equiv.swap_apply_right, max_eq_left h.le]
      simpa only [fk, hkm] using congrArg (fun idx => qBit idx v.val) hfk.symm
    · by_cases hkM : k = max p q
      · rw [hkM, qBit_setQBit_of_ne hlt.ne', qBit_setQBit_self hmax]
        have hfk : (σ ⟨max p q, hmax⟩).val = min p q := by
          dsimp only [σ]
          rcases lt_or_gt_of_ne hne with h | h
          · rw [show (⟨max p q, hmax⟩ : Fin n) = ⟨q, hq⟩ from Fin.ext (max_eq_right h.le),
              Equiv.swap_apply_right, min_eq_left h.le]
          · rw [show (⟨max p q, hmax⟩ : Fin n) = ⟨p, hp⟩ from Fin.ext (max_eq_left h.le),
              Equiv.swap_apply_left, min_eq_right h.le]
        simpa only [fk, hkM] using congrArg (fun idx => qBit idx v.val) hfk.symm
      · rw [qBit_setQBit_of_ne hkm, qBit_setQBit_of_ne hkM]
        have hkp : fk ≠ ⟨p, hp⟩ := by
          intro heq
          have : k = p := congrArg Fin.val heq
          rcases lt_or_gt_of_ne hne with h | h
          · exact hkm (by omega)
          · exact hkM (by omega)
        have hkq : fk ≠ ⟨q, hq⟩ := by
          intro heq
          have : k = q := congrArg Fin.val heq
          rcases lt_or_gt_of_ne hne with h | h
          · exact hkM (by omega)
          · exact hkm (by omega)
        rw [Equiv.swap_apply_of_ne_of_ne hkp hkq]
  apply Matrix.ext_of_mulVec_single
  intro s
  rw [swap, matrix_ofGate, ← applyGate_eq_gateMatrix_mulVec (qGateWellFormed_swap hlt hmax),
    permute_basis]
  funext t
  rw [applyGate_swap hlt hmax, hinv t, Pi.single_apply, Pi.single_apply]
  have hsq (u : Fin (2 ^ n)) : basisPerm σ (basisPerm σ u) = u := by
    apply fin_eq_of_qBit_eq
    intro k hk
    have h1 := basisPerm_bit σ (basisPerm σ u) (σ ⟨k, hk⟩)
    have h2 := basisPerm_bit σ u ⟨k, hk⟩
    have hss : σ (σ ⟨k, hk⟩) = ⟨k, hk⟩ := Equiv.swap_apply_self _ _ _
    rw [hss] at h1
    rw [← hbit ⟨k, hk⟩, h1, h2, hbit]
  have hsym : basisPerm σ t = s ↔ t = basisPerm σ s :=
    ⟨fun h => by rw [← h, hsq t], fun h => by rw [h, hsq s]⟩
  simp only [hsym, σ]

/-- Action of `cnot c t` on a computational basis ket, without unfolding the legacy encoding. -/
theorem cnot_basis (c t : ℕ) (hne : c ≠ t) (hc : c < n) (ht : t < n) (s : Fin (2 ^ n)) :
    (cnot c t hne hc ht).matrix *ᵥ Pi.single s 1 = Pi.single (cnotIndex n c t s) 1 := by
  rw [cnot, matrix_ofGate, ← applyGate_eq_gateMatrix_mulVec
    (controlledGate_wellFormed xGate xGate_unitary hne hc ht)]
  exact applyGate_cnot_single hne hc ht s

/-- Single-qubit gate action on a computational basis ket for `p < n`. -/
theorem singleQubitGate_basis (p : ℕ) (hp : p < n) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (t : Fin (2 ^ n)) : singleQubitGate n p U *ᵥ Pi.single t 1 =
      ∑ b : Fin 2, U b (qBit p t.val) • Pi.single (setQBit n p b t) 1 := by
  funext s
  have key (b : Fin 2) : s = setQBit n p b t ↔
      (∀ i : Fin n, i.val ≠ p → qBit i.val s.val = qBit i.val t.val) ∧ qBit p s.val = b := by
    constructor
    · rintro rfl
      exact ⟨fun i hi => qBit_setQBit_of_ne hi _ _, qBit_setQBit_self hp _ _⟩
    · rintro ⟨h, hb⟩
      apply fin_eq_of_qBit_eq
      intro i hi
      by_cases he : i = p
      · simpa only [he, qBit_setQBit_self hp] using hb
      · rw [qBit_setQBit_of_ne he]; exact h ⟨i, hi⟩ he
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, singleQubitGate, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, key, mul_ite, mul_one, mul_zero]
  by_cases h : ∀ i : Fin n, i.val ≠ p → qBit i.val s.val = qBit i.val t.val
  · rw [ite_eq_left h]
    symm
    calc
      _ = ∑ b : Fin 2, if qBit p s.val = b then U b (qBit p t.val) else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> tauto
      _ = _ := Fintype.sum_ite_eq _ _
  · simp only [h, false_and, ite_false, Finset.sum_const_zero]

/-- Pauli `X` on wire `p < n` flips bit `p` of a computational basis ket. -/
theorem x_basis (p : ℕ) (hp : p < n) (s : Fin (2 ^ n)) :
    (x p hp).matrix *ᵥ Pi.single s 1 = Pi.single (flipBit n p s) 1 := by
  rw [x, matrix_ofGate, singleQubitGate_basis p hp, Fin.sum_univ_two, complexOfGRatMatrix_xGate]
  have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> simp
  rcases h01 (qBit p s.val) with h0 | h1
  · rw [h0]
    have hf : setQBit n p 1 s = flipBit n p s := by
      simp only [setQBit, h0, Fin.zero_ne_one, ite_false]
    simp [hf]
  · rw [h1]
    have hf : setQBit n p 0 s = flipBit n p s := by
      simp only [setQBit, h1, one_ne_zero, ite_false]
    simp [hf]

/-- Hadamard on wire `p < n` applied to a basis ket with `qBit p s.val = 0` yields equal positive
amplitudes `(Real.sqrt 2 : ℂ)⁻¹`. -/
theorem hadamardOn_basis_zero (p : ℕ) (hp : p < n) (s : Fin (2 ^ n)) (hs : qBit p s.val = 0) :
    (hadamardOn p hp).matrix *ᵥ Pi.single s 1 = ((Real.sqrt 2 : ℂ)⁻¹) •
      (Pi.single s 1 + Pi.single (setQBit n p 1 s) 1) := by
  rw [hadamardOn, matrix_ofGate, singleQubitGate_basis p hp, Fin.sum_univ_two, hs,
    ← hs, setQBit_qBit, hs]
  simp [hadamard, smul_add]

/-- Coherent control of `C` on `n` wires by one new most-significant wire (wire `n`, the high
register of `qubitSplit n 1`). The `0`-control sector is the exact identity, so a global phase on
`C` becomes an observable relative phase. -/
noncomputable def controlled (C : UnitaryCircuit n) : UnitaryCircuit (n + 1) := by
  let B (b : Fin (2 ^ 1)) := if b = 0 then (1 : Matrix (Fin (2 ^ n)) _ ℂ) else C.matrix
  have hB (b) : B b ∈ Matrix.unitaryGroup _ ℂ := by
    dsimp only [B]; split <;> first | exact Submonoid.one_mem _ | exact C.eval.2
  refine ofGate ⟨Matrix.reindex (qubitSplit n 1) (qubitSplit n 1) (Matrix.blockDiagonal B),
    Matrix.submatrix_equiv_mem_unitary.mpr ?_⟩
  rw [← Matrix.unitaryGroup, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
  congr 1
  funext b
  exact Matrix.mem_unitaryGroup_iff'.mp (hB b)

/-- Entrywise block action of `C.controlled` in the `qubitSplit n 1` basis. -/
theorem matrix_controlled_apply (C : UnitaryCircuit n) (s t : Fin (2 ^ n)) (a b : Fin 2) :
    C.controlled.matrix (qubitSplit n 1 (s, a)) (qubitSplit n 1 (t, b)) =
      if a = b then (if a = 0 then (1 : Matrix _ _ ℂ) else C.matrix) s t else 0 := by
  simp [controlled, Matrix.reindex_apply, Matrix.blockDiagonal_apply]

/-- Equality of exact circuit matrices on `n` qubits up to a unit global phase `z` (`‖z‖ = 1`).
This is weaker than matrix equality and is not a congruence beneath `controlled`. -/
def PhaseEquivalent (C D : UnitaryCircuit n) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ C.matrix = z • D.matrix

end UnitaryCircuit
end Cslib.Complexity.Classes
