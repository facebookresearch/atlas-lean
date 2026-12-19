/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Testing a proposed family of permanent circuits

A single formula for expansion along the first row turns a proposed family into a sequence of
polynomial identity tests. The check at size $t$ compares two *circuits* on symbolic inputs,
not evaluations at a chosen sample of matrices. The candidates are not assumed correct: the
base identity and a zero residual at every successive size are necessary and sufficient.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, proof of Lemma 16.25, pp. 294–295,
<https://theory.cs.princeton.edu/complexity/book.pdf>. We isolate the deterministic circuit
verification construction; we make no complexity-class containment or hardness claim.
-/

public section

namespace Cslib.Complexity.Algebraic.PermanentCheck

open ArithmeticCircuit Finset Matrix

local notation "Cell[" n "]" => (Fin n × Fin n)
local notation "Circ" R:arg n:arg => ArithmeticCircuit R (Cell[n]) Unit

private def readOp {F A R : Type*} {n : ℕ} (k : F → R) (v : A → R) (env : Fin n → R) :
    ArithmeticOperand F A n → R
  | .constant c => k c
  | .input a => v a
  | .node j => env j

private def readGate {F A R : Type*} [Ring R] {n : ℕ} (k : F → R) (v : A → R) (env : Fin n → R) :
    ArithmeticGate F A n → R
  | .add a b => readOp k v env a + readOp k v env b
  | .sub a b => readOp k v env a - readOp k v env b
  | .mul a b => readOp k v env a * readOp k v env b

private def node {F A R : Type*} [Ring R] (k : F → R) (c : ArithmeticCircuit F A Unit) (v : A → R)
    (i : Fin c.size) : R :=
  readGate k v (fun j ↦ node k c v ⟨j.val, j.isLt.trans i.isLt⟩) (c.gate i)
termination_by i.val

private def interp {F A R : Type*} [Ring R] (k : F → R) (c : ArithmeticCircuit F A Unit)
    (v : A → R) : R := readOp k v (node k c v) (c.output ())

private theorem specialize {F A B : Type*} [CommRing F] (c : ArithmeticCircuit F A Unit)
    (wire : A → B) (x : B → F) :
    MvPolynomial.eval x (interp MvPolynomial.C c (fun a ↦ MvPolynomial.X (wire a))) =
      c.evaluate (x ∘ wire) () := by
  let v : A → MvPolynomial B F := fun a ↦ MvPolynomial.X (wire a)
  have hop {n : ℕ} (env : Fin n → MvPolynomial B F) (u : Fin n → F)
      (he : ∀ j, MvPolynomial.eval x (env j) = u j) (a : ArithmeticOperand F A n) :
      MvPolynomial.eval x (readOp MvPolynomial.C v env a) = a.evaluate (x ∘ wire) u := by
    cases a <;> simp [v, readOp, ArithmeticOperand.evaluate, he]
  have hn (j : Fin c.size) : MvPolynomial.eval x (node MvPolynomial.C c v j) =
      c.evaluateNode (x ∘ wire) j := by
    induction j using (measure fun i : Fin c.size ↦ i.val).wf.induction with
    | h j ih =>
      rw [node, ArithmeticCircuit.evaluateNode]
      cases c.gate j <;> simp only [readGate, ArithmeticGate.evaluate, map_add, map_sub, map_mul]
      all_goals congr 1 <;> apply hop <;> exact fun k ↦ ih _ k.isLt
  exact hop _ _ hn _

private def skip {n : ℕ} (j : Fin (n + 1)) (a : Cell[n]) : Cell[n + 1] := (a.1.succ,j.succAbove a.2)

private theorem laplace {R : Type*} [CommSemiring R] (n : ℕ) (x : Cell[n + 2] → R) :
    Matrix.permanent (fun i j ↦ x (i,j)) =
      ∑ j : Fin (n + 2), x (0,j) * Matrix.permanent (fun r s ↦ x (skip j (r,s))) := by
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) R := fun i j ↦ x (i,j)
  let B (j : Fin (n + 2)) : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun r s ↦ x (skip j (r,s))
  change A.permanent = ∑ j, x (0,j) * (B j).permanent
  have expand (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
      M.permanent = ∑ p : Equiv.Perm (Fin (n + 1)), ∏ i, M i (p i) := by
    rw [← Matrix.permanent_transpose]; rfl
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm (fun p ↦ ∏ i, Aᵀ (p i) i),
    Fintype.sum_prod_type]; apply sum_congr rfl; intro j _
  rw [expand, mul_sum]; apply sum_congr rfl; intro p _
  rw [Fin.prod_univ_succ]; simp only [Equiv.Perm.decomposeFin'_symm,
    Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ]; rfl

/-- **Polynomial computed by a scalar arithmetic circuit on matrix entries.**
Given a division-free circuit with ground-ring constants and one output, replace each matrix
input position by its own variable and evaluate every gate in the multivariate polynomial ring.
The resulting polynomial specializes to the numerical circuit output at every matrix.

Source: Arora and Barak, 8 January 2007 draft, proof of Lemma 16.25, p. 295,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the symbolic circuit semantics
used to form the polynomial identities in the source's inductive verifier. -/
noncomputable def symbolic {F : Type*} [CommRing F] {n : ℕ} (c : Circ F n) :
    MvPolynomial (Cell[n]) F := interp MvPolynomial.C c MvPolynomial.X

/-- **Residual polynomial for adjacent proposed permanent circuits.**
Given arithmetic circuits $D$ and $C$ on square matrices of orders $n$ and $n + 1$, respectively,
compute $C(X)$ minus the sum, over first-row columns $j$, of $X_{0j}$ times a copy of $D$
with its input wires sent to the minor deleting row zero and column $j$. Assign every input
its own indeterminate. A zero residual is a formal polynomial identity over the ground ring.

Source: Arora and Barak, 8 January 2007 draft, proof of Lemma 16.25, p. 295,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source verifies a guessed sequence
of algebraic circuits through this first-row identity. This defines the actual test polynomial;
it is not a test at selected numerical matrices. -/
noncomputable def residual {F : Type*} [CommRing F] {n : ℕ} (small : Circ F n)
    (big : ArithmeticCircuit F (Cell[n + 1]) Unit) : MvPolynomial (Cell[n + 1]) F :=
  interp MvPolynomial.C big MvPolynomial.X -
    ∑ j : Fin (n + 1), MvPolynomial.X (0,j) * interp MvPolynomial.C small
      (fun a ↦ MvPolynomial.X (skip j a))

/-- **A family passes the first-row identity checks exactly when it computes permanent.**
Over an infinite field, consider a proposed scalar arithmetic circuit for each positive order up
to $m+1$. Check the order-one circuit against its only input entry, and each successive order
against the first-row residual. All these polynomials are identically zero if and only if all
circuits in range compute the permanent at every matrix. Without the base check, an identically
zero family would satisfy every recurrence check.

Source: Arora and Barak, 8 January 2007 draft, proof of Lemma 16.25, p. 295,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book inductively verifies its
candidate circuits by polynomial identity testing. Here soundness and completeness concern
this verifier, not the complexity-class conclusion of the lemma. -/
theorem family_iff {F : Type*} [Field F] [Infinite F]
    (c : (n : ℕ) → ArithmeticCircuit F (Cell[n + 1]) Unit) (m : ℕ) :
    (symbolic (c 0) = MvPolynomial.X (0,0) ∧
      ∀ n < m, residual (c n) (c (n + 1)) = 0) ↔
    ∀ n ≤ m, ∀ x : Cell[n + 1] → F,
      (c n).evaluate x () = Matrix.permanent (fun i j ↦ x (i,j)) := by
  have one (x : Cell[1] → F) : Matrix.permanent (fun i j : Fin 1 ↦ x (i,j)) = x (0,0) :=
    Matrix.permanent_unique (fun i j : Fin 1 ↦ x (i,j))
  have ev {k : ℕ} (b : Circ F k) (x : Cell[k] → F) :
      MvPolynomial.eval x (symbolic b) = b.evaluate x () :=
    specialize b id x
  have step (n) (x : Cell[n + 2] → F) : MvPolynomial.eval x (residual (c n) (c (n + 1))) =
      (c (n + 1)).evaluate x () - ∑ j, x (0,j) * (c n).evaluate (x ∘ skip j) () := by
    change MvPolynomial.eval x (symbolic _ - _) = _
    simp [ev, specialize]
  constructor
  · rintro ⟨base,st⟩ n hn; induction n with
    | zero => intro x; have h := congrArg (MvPolynomial.eval x) base
              simpa only [one, ev, MvPolynomial.eval_X] using h
    | succ n ih =>
      intro x; have h := congrArg (MvPolynomial.eval x) (st n (by omega))
      rw [step, map_zero, sub_eq_zero] at h
      rw [h, laplace]; apply sum_congr rfl; intro j _; rw [ih (by omega)]; rfl
  · intro good; constructor
    · apply MvPolynomial.funext; intro x
      simpa only [one, ev, MvPolynomial.eval_X] using good 0 (Nat.zero_le _) x
    · intro n hn; apply MvPolynomial.funext; intro x
      rw [step, map_zero, good (n + 1) (by omega), laplace]; apply sub_eq_zero.mpr
      apply sum_congr rfl; intro j _; rw [good n (by omega)]; rfl

private def fill {F A : Type*} [Ring F] (c : ArithmeticCircuit F A Unit) (x : A → F) :
    (k : ℕ) → k ≤ c.size → Vector F k × ℕ
  | 0, _ => (#v[], 0)
  | k + 1, h =>
    let (prev, clock) := fill c x k (by omega)
    (prev.push ((c.gate ⟨k,h⟩).evaluate x prev.get), clock + 1)

private theorem get_push_last {F : Type*} {k : ℕ} (a : Vector F k) (v : F) :
    (a.push v).get (Fin.last k) = v := Vector.getElem_push_eq

private theorem get_push_old {F : Type*} {k : ℕ} (a : Vector F k) (v : F) (j : Fin k) :
    (a.push v).get j.castSucc = a.get j := Vector.getElem_push_lt j.isLt

private theorem fill_spec {F A : Type*} [Ring F] (c : ArithmeticCircuit F A Unit) (x : A → F)
    (k : ℕ) (h : k ≤ c.size) : (fill c x k h).2 = k ∧ ∀ j : Fin k,
      (fill c x k h).1.get j = c.evaluateNode x ⟨j.val,j.isLt.trans_le h⟩ := by
  induction k with
  | zero => exact ⟨rfl, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨hc,hv⟩ := ih (by omega)
    refine ⟨by simp [fill, hc], ?_⟩
    intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [fill, get_push_last]
      rw [ArithmeticCircuit.evaluateNode]
      congr 1; exact funext hv
    · simpa only [fill, get_push_old, Fin.val_castSucc] using hv i

private def scalar {F A : Type*} [Ring F] (c : ArithmeticCircuit F A Unit) (x : A → F) : F × ℕ :=
  let (values,t) := fill c x c.size le_rfl
  ((c.output ()).evaluate x values.get, t)

private theorem scalar_spec {F A : Type*} [Ring F] (c : ArithmeticCircuit F A Unit) (x : A → F) :
    scalar c x = (c.evaluate x (), c.size) := by
  obtain ⟨ht,hv⟩ := fill_spec c x c.size le_rfl
  have he : (fill c x c.size le_rfl).1.get = c.evaluateNode x := funext hv
  simp [scalar, he, ht, ArithmeticCircuit.evaluate]

private def accum {F : Type*} [Ring F] {t : ℕ} (f : Fin t → F × F × ℕ) :
    List (Fin t) → F × ℕ
  | [] => (0,0)
  | i :: is =>
    let (r,z,c) := f i
    let (v,k) := accum f is
    (r*z + v, c + 2 + k)

private theorem accum_spec {F : Type*} [Ring F] {t : ℕ} (f : Fin t → F × F × ℕ) (s : ℕ)
    (hs : ∀ j, (f j).2.2 = s) (js : List (Fin t)) :
    accum f js = ((js.map fun i ↦ (f i).1 * (f i).2.1).sum, js.length * (s+2)) := by
  induction js with
  | nil => simp [accum]
  | cons j js ih => simp [accum, ih, hs, Nat.succ_mul, Nat.add_comm]

/-- **Evaluating one first-row identity with a scalar-operation counter.**
Given proposed order-$n$ and order-$(n+1)$ circuits, evaluate the larger one on the input
matrix. Evaluate one copy of the smaller circuit per deleted column, multiplying each result
by its first-row coefficient and adding it into an accumulator. Subtract the result from the
larger output. Gate values in each copy are stored once. Input wiring and indexing are not
scalar operations; no running-time bound for an identity-testing algorithm is assumed.

Source: Arora and Barak, 8 January 2007 draft, proof of Lemma 16.25, p. 295,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the test circuit in
that proof on a supplied matrix and counts its scalar arithmetic operations. -/
def trial {F : Type*} [CommRing F] {n : ℕ} (small : Circ F n)
    (big : ArithmeticCircuit F (Cell[n + 1]) Unit) (x : Cell[n + 1] → F) : F × ℕ :=
  let (v,b) := scalar big x
  let (a,k) := accum (fun j ↦ (x (0,j), scalar small (x ∘ skip j))) (List.finRange (n + 1))
  (v-a,b+k+1)

/-- **Value and size of the compiled first-row check.**
For candidate circuits of sizes $s,b$ on orders $n,n+1$, the numerical run is evaluation
of the formal residual at the supplied matrix. Its cost is exactly $b+(n+1)(s+2)+1$ scalar
gates: one large circuit, $n+1$ smaller copies with two accumulation operations apiece, and a
final subtraction. The identity is about a check circuit, not the cost of testing if its
polynomial vanishes everywhere.

Source: Arora and Barak, 8 January 2007 draft, proof of Lemma 16.25, p. 295,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source requires the check circuit
to have polynomial size. The exact count and specialization identity are proved here. -/
theorem trial_spec {F : Type*} [CommRing F] {n : ℕ} (small : Circ F n)
    (big : ArithmeticCircuit F (Cell[n + 1]) Unit) (x : Cell[n + 1] → F) :
    trial small big x = (MvPolynomial.eval x (residual small big),
      big.size + (n + 1) * (small.size + 2) + 1) := by
  unfold trial
  rw [scalar_spec, accum_spec _ small.size (fun j ↦ by simp [scalar_spec])]
  have he : MvPolynomial.eval x (interp MvPolynomial.C big MvPolynomial.X) = big.evaluate x () :=
    specialize big id x
  have hsum (f : Fin (n + 1) → F) : ((List.finRange (n + 1)).map f).sum = ∑ j, f j := by
    rw [← List.sum_toFinset f (List.nodup_finRange _), List.toFinset_finRange]
  simp only [residual, map_sub, map_sum, map_mul, MvPolynomial.eval_X, scalar_spec, he,
    specialize, List.length_finRange, hsum]

end Cslib.Complexity.Algebraic.PermanentCheck
