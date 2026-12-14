/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
public import CSLibExt.Crypto.Framework.Asymptotic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Computability.BinaryNatEncoding

/-! # The short integer solution problem with a coordinate bound -/

@[expose] public section

namespace Cslib.Crypto.Lattice.ShortIntegerSolution

open Cslib.Crypto.Framework Cslib.Turing MetaMathlibExt.BitstringEncoding
open Cslib.Probability.PMF (uniformOfFintype)
open scoped Matrix

variable {n m q : ℕ}

/-- The additive subgroup of integer vectors that a matrix over `ZMod q` sends to zero
when its vector argument is reduced modulo `q`. For positive `q` this is the q-ary
kernel lattice in integer coordinates.

Source: [Peikert, *A Decade of Lattice Cryptography*
(§4.1.1, Eqs. (4.1.1)–(4.1.2), pp. 18–19)][peikert2016latticesurvey]. -/
def kernel (A : Matrix (Fin n) (Fin m) (ZMod q)) : AddSubgroup (Fin m → ℤ) where
  carrier := {z | A *ᵥ (fun j => (z j : ZMod q)) = 0}
  zero_mem' := by
    change A *ᵥ (fun _ => ((0 : ℤ) : ZMod q)) = 0
    simp only [Int.cast_zero]
    rw [show (fun _ : Fin m => (0 : ZMod q)) = 0 from rfl, Matrix.mulVec_zero]
  add_mem' := by
    intro x y hx hy
    change A *ᵥ (fun j => (x j : ZMod q)) = 0 at hx
    change A *ᵥ (fun j => (y j : ZMod q)) = 0 at hy
    change A *ᵥ (fun j => ((x j + y j : ℤ) : ZMod q)) = 0
    simp only [Int.cast_add]
    rw [show (fun j => (x j : ZMod q) + (y j : ZMod q)) =
      (fun j => (x j : ZMod q)) + (fun j => (y j : ZMod q)) from rfl, Matrix.mulVec_add,
      hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change A *ᵥ (fun j => (x j : ZMod q)) = 0 at hx
    change A *ᵥ (fun j => ((-x j : ℤ) : ZMod q)) = 0
    simp only [Int.cast_neg]
    rw [show (fun j => -(x j : ZMod q)) = -(fun j => (x j : ZMod q)) from rfl,
      Matrix.mulVec_neg, hx, neg_zero]

/-- A short integer solution for a matrix `A` and bound `β` is a nonzero integer vector
in the modular kernel with every absolute coordinate at most `β`. This is the
supremum-norm variant, not the Euclidean constraint with the same bound.

Source: [Peikert, *A Decade of Lattice Cryptography*
(Definition 4.1.1, p. 18)][peikert2016latticesurvey] for the nonzero modular relation;
[Micciancio and Peikert, *Hardness of SIS and LWE with Small Parameters*
(Theorems 1.1 and 3.8, author manuscript pp. 3 and 18)][micciancioPeikert2013sis] for
bounding each coordinate. That the simultaneous Euclidean bound is redundant when it is at
least `√m` times the coordinate bound is derived here (`euclideanNorm_bounds`). -/
def IsSolution (β : ℕ) (A : Matrix (Fin n) (Fin m) (ZMod q)) (z : Fin m → ℤ) : Prop :=
  z ≠ 0 ∧ z ∈ kernel A ∧ ∀ j, (z j).natAbs ≤ β

lemma mem_kernel_iff {A : Matrix (Fin n) (Fin m) (ZMod q)} {z : Fin m → ℤ} :
    z ∈ kernel A ↔ A *ᵥ (fun j => (z j : ZMod q)) = 0 := Iff.rfl

private lemma norm_intCast (a : ℤ) : ‖(a : ℝ)‖ = (a.natAbs : ℝ) := by
  simp [Nat.cast_natAbs, Real.norm_eq_abs]

lemma isSolution_iff_supNorm {β : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {z : Fin m → ℤ} : IsSolution β A z ↔
      z ≠ 0 ∧ z ∈ kernel A ∧ ‖fun j => (z j : ℝ)‖ ≤ (β : ℝ) := by
  rw [IsSolution, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg β)]
  simp only [norm_intCast, Nat.cast_le]

/-- The Euclidean norm of an integer vector dominates every absolute coordinate. If
all `m` absolute coordinates are bounded by a nonnegative integer `β`, the Euclidean
norm is at most `√m * β`. Thus the coordinate bound can differ from the Euclidean
constraint by a dimension-dependent factor.

Source: [Micciancio and Peikert, *Hardness of SIS and LWE with Small Parameters*
(Theorems 1.1 and 3.8, author manuscript pp. 3 and 18)][micciancioPeikert2013sis] uses
both bounds. The norm comparison is derived here. -/
theorem euclideanNorm_bounds (z : Fin m → ℤ) (β : ℕ) :
    (∀ j, ((z j).natAbs : ℝ) ≤ ‖WithLp.toLp 2 (fun i => (z i : ℝ))‖) ∧
    ((∀ j, (z j).natAbs ≤ β) →
      ‖WithLp.toLp 2 (fun i => (z i : ℝ))‖ ≤ Real.sqrt m * (β : ℝ)) := by
  constructor
  · intro j
    rw [← norm_intCast, EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (z j : ℝ))]
    apply Real.sqrt_le_sqrt
    simpa only [PiLp.toLp_apply] using
      (Finset.single_le_sum (f := fun i : Fin m => ‖(z i : ℝ)‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  · intro h
    rw [EuclideanSpace.norm_eq]
    calc
      _ ≤ Real.sqrt ((m : ℝ) * (β : ℝ)^2) := by
        apply Real.sqrt_le_sqrt
        calc
          _ ≤ ∑ _ : Fin m, (β : ℝ)^2 := Finset.sum_le_sum fun i _ => by
            rw [PiLp.toLp_apply, norm_intCast]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h i) _
          _ = _ := by simp
      _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- If the modulus is positive and there is a column, a coordinate bound at least the
modulus makes the search relation nonempty for every matrix: a vector with just one
coordinate equal to the modulus reduces to zero modulo that modulus.

Source: [Peikert, *A Decade of Lattice Cryptography*
(observations after Definition 4.1.1, p. 18)][peikert2016latticesurvey]. The same
vector witnesses both the Euclidean and coordinate versions. -/
theorem exists_solution_of_modulus_le [NeZero q] {β : ℕ}
    (A : Matrix (Fin n) (Fin (m + 1)) (ZMod q)) (h : q ≤ β) :
    ∃ z, IsSolution β A z := by
  classical
  let z : Fin (m + 1) → ℤ := Pi.single 0 (q : ℤ)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro hz
    have hq : q ≠ 0 := NeZero.ne q
    exact hq (by simpa [z] using congrFun hz 0)
  · rw [mem_kernel_iff]
    have hzero : (fun j => (z j : ZMod q)) = 0 := by
      funext j
      by_cases hj : j = 0
      · subst j; simp [z]
      · simp [z, Pi.single_eq_of_ne hj]
    rw [hzero, Matrix.mulVec_zero]
  · intro j
    by_cases hj : j = 0
    · simpa [z, hj] using h
    · simp [z, Pi.single_eq_of_ne hj]

/-- A single SIS trial samples a matrix uniformly from all matrices of the given
shape over the positive modulus. The response law may depend on that matrix; the
trial succeeds exactly when the response is a short integer solution. A missing
or undecodable response loses.

Source: [Peikert, *A Decade of Lattice Cryptography*
(Definition 4.1.1, p. 18)][peikert2016latticesurvey] for uniform input and the search
experiment, with the coordinate bound of
[Micciancio and Peikert, *Hardness of SIS and LWE with Small Parameters*
(Theorem 1.1, author manuscript p. 3)][micciancioPeikert2013sis]. -/
noncomputable def trial [NeZero q] (β : ℕ)
    (answer : Matrix (Fin n) (Fin m) (ZMod q) → PMF (Option (Fin m → ℤ))) : PMF Bool := by
  classical
  exact (uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
    (answer A).map fun o => o.any fun z => decide (IsSolution β A z)

/-- The binary-word input for the uniform-machine SIS experiment contains the security
parameter in unary, the dimensions and modulus in binary, and the representatives of the
matrix entries in row-major order. The components use the library's self-delimiting encoding.

Source: the word representation is derived here. -/
def encodeInstance (κ : ℕ) (A : Matrix (Fin n) (Fin m) (ZMod q)) : List Bool :=
  bitEncode (List.replicate κ true, n, m, q, List.ofFn fun i => List.ofFn fun j => (A i j).val)

/-- Decode a vector from a list of sign and binary-magnitude pairs. A true sign gives a
nonnegative coordinate. Decoding fails on a malformed list or one of the wrong length.

Source: the word representation is derived here. -/
def decodeVector (m : ℕ) (word : List Bool) : Option (Fin m → ℤ) := do
  let xs : List (Bool × ℕ) ← bitDecode word
  if h : xs.length = m then
    some fun j =>
      let a := xs[j.cast h.symm]
      if a.1 then (a.2 : ℤ) else -(a.2 : ℤ)
  else none

/-- The uniform short integer solution assumption for functions giving the row count,
column count, positive modulus and coordinate bound at each security parameter. For every
single random-tape Turing machine with worst-case time polynomial in the encoded input
length, its probability of producing a short integer solution on a uniform matrix is
negligible in the security parameter. The input includes the parameter in unary. The
matrix draw and the machine's fair-bit tape are independent. This is an assumption, not
a claim that a family is hard.

Source: [Peikert, *A Decade of Lattice Cryptography*
(Definition 4.1.1, p. 18)][peikert2016latticesurvey] for the search problem and
[Micciancio and Peikert, *Hardness of SIS and LWE with Small Parameters*
(Theorem 1.1, author manuscript p. 3)][micciancioPeikert2013sis] for average-case
success and the coordinate bound. The finite random-tape machine formulation is derived here. -/
def Assumption (n m q β : ℕ → ℕ) [∀ κ, NeZero (q κ)] : Prop :=
  ∀ {k s : ℕ} (M : RandomTapeTM k s) (hM : M.IsPPT), NegligibleAdv fun κ =>
    winProb (trial (n := n κ) (q := q κ) (β κ) fun A =>
      (M.outputLaw hM (encodeInstance κ A)).map (decodeVector (m κ)))

end Cslib.Crypto.Lattice.ShortIntegerSolution
