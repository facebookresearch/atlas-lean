/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.NCPoly
public import MathlibExt.Computability.SemialgebraicInstance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix exponentials and spectral decompositions in polynomial depth

Uniform bounded fan-in circuits approximate the exponential of a Hermitian matrix, and a
spectral decomposition of it, in depth polylogarithmic in the dimension, the norm bound and the
accuracy. For dimension `2 ^ poly(n)` the depth is `poly(n)`.

Source: R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", Journal of the ACM 58(6)
(2011), arXiv:0907.4737v2, Section 2.4, the two problems "Matrix exponentials" and "Spectral
decompositions" that it states are in NC, with the truncated-series and
characteristic-polynomial arguments it gives for them.
-/

@[expose] public section

namespace WantedExt.TheoryOfComputation.MatrixExponentialsInPolynomialDepthWanted

open Cslib.Complexity.Classes MetaMathlibExt.BitstringEncoding
open scoped Matrix.Norms.L2Operator

/-- **An instance of the matrix problems.** The dimension `dim`, a norm bound `bound`, a
positive accuracy `accuracy`, and the entries of a `dim × dim` complex matrix with rational
real and imaginary parts, listed row by row as pairs.

The rational real and imaginary parts are the source's assumption on matrix computations
(arXiv:0907.4737v2, Section 2.4, the paragraph beginning "To discuss the second property"),
which represents such a rational as a pair of integers in binary. Gathering the dimension, the
norm bound and the accuracy into one instance is derived here. -/
structure Instance where
  /-- The dimension `D` of the matrix. -/
  dim : ℕ
  /-- The bound `K` on the operator norm of the matrix. -/
  bound : ℕ
  /-- The accuracy `ε` the output must achieve. -/
  accuracy : ℚ
  /-- The entries of the matrix, row by row, as pairs of real and imaginary parts. -/
  entries : List (ℚ × ℚ)

/-- The complex matrix that a list of rational pairs describes in dimension `D`, row by row;
positions the list does not reach are zero. Reading a list of pairs as a matrix this way is
derived here; the source fixes only that the entries are rationals given in binary. -/
def matrixOfEntries (D : ℕ) (entries : List (ℚ × ℚ)) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j =>
    match entries[(i : ℕ) * D + (j : ℕ)]? with
    | some (a, b) => Complex.mk (a : ℝ) (b : ℝ)
    | none => 0

/-- The matrix of an instance. -/
def Instance.matrix (I : Instance) : Matrix (Fin I.dim) (Fin I.dim) ℂ :=
  matrixOfEntries I.dim I.entries

/-- An instance as a bitstring, through this repository's canonical encodings of naturals,
rationals, pairs and lists. The choice of encoding is derived here; the source fixes only that
rationals are pairs of integers in binary. -/
def Instance.encode (I : Instance) : List Bool :=
  bitEncode (((I.dim, I.bound), (I.accuracy, I.entries)) : (ℕ × ℕ) × ℚ × List (ℚ × ℚ))

/-- The size parameter of an instance, `D + K + ⌈1/ε⌉`, in which the size bounds below are
polynomial. Derived here: the source states only that the problems are in NC. -/
noncomputable def Instance.sizeParam (I : Instance) : ℕ :=
  I.dim + I.bound + ⌈I.accuracy⁻¹⌉.toNat

/-- The depth parameter of an instance, `log D + log K + log ⌈1/ε⌉`, in which the depth bounds
below are polynomial; a polynomial in it bounds, and is bounded by, a polynomial in the three
logarithms separately. Derived here: the source states only that the problems are in NC. -/
noncomputable def Instance.depthParam (I : Instance) : ℕ :=
  Nat.log 2 I.dim + Nat.log 2 I.bound + Nat.log 2 ⌈I.accuracy⁻¹⌉.toNat

/-- **The output of a circuit with several output gates.** The values of the last `m` gates of
`C` on input `x`, in order. The circuits of `NCPoly` output one bit, the value of their last
gate, which is the case `m = 1`; the problems here output a matrix, so a circuit designates its
last `m` gates as its output. Derived here: the source speaks of circuits computing functions
without fixing how their output bits are read. -/
def circuitOutput {n : ℕ} (C : List (ACGate n)) (m : ℕ) (x : List Bool) : List Bool :=
  let vals := circuitEval C (fun i => x.getD (i : ℕ) false)
  vals.drop (vals.length - m)

/-- **A uniform family computing a matrix-valued function within the stated bounds.** There is
a polynomial-space uniform family `C` of well-formed, mod-free, bounded fan-in circuits, and a
polynomial-space computable output length, such that on the encoding of an admissible instance
`I`, which the circuit family takes at the length of `I.encode`, the circuit has depth at most
`depth(I.depthParam)` and at most `size(I.sizeParam)` gates, and its output decodes to a list of
rational pairs standing in the relation `R` with `I`.

`Admissible` selects the instances the problem promises something about, and `R I out` is the
required relation between the instance and the list the circuit outputs. Derived here: the
source states that the problems are in NC and does not give the bounds in this form. -/
def ComputesMatrixFunction (Admissible : Instance → Prop)
    (R : Instance → List (ℚ × ℚ) → Prop) : Prop :=
  ∃ depth size : Polynomial ℕ, ∃ C : (n : ℕ) → List (ACGate n), ∃ outLen : ℕ → ℕ,
    PolySpaceUniformCircuitFamily C ∧
    (∃ f : List Bool → List Bool, PolySpaceComputable f ∧
      ∀ n, bitDecode (f (List.replicate n true)) = some (outLen n)) ∧
    ∀ I : Instance, Admissible I →
      (WellFormedCircuit (C I.encode.length) ∧ IsModFree (C I.encode.length) ∧
        IsFanInLeTwo (C I.encode.length) ∧
        (C I.encode.length).length ≤ size.eval I.sizeParam ∧
        circuitDepth (C I.encode.length) ≤ depth.eval I.depthParam) ∧
      ∃ out : List (ℚ × ℚ),
        bitDecode (circuitOutput (C I.encode.length) (outLen I.encode.length) I.encode) =
            some out ∧
          R I out

/-- **The bit length of a rational**, the larger of the bit lengths of its numerator and its
denominator, each written in binary. -/
def ratBits (q : ℚ) : ℕ := max (Nat.size q.num.natAbs) (Nat.size q.den)

/-- **Admissible instances, at precision `prec`.** The dimension is positive, the accuracy is
positive, the entries list the whole matrix, the matrix is Hermitian, its operator norm is at
most the bound, and every real and imaginary part of an entry is a rational of at most
`prec(log D + log K + log ⌈1/ε⌉)` bits.

The norm bound is the source's promise `‖M‖ ≤ k` on its "Matrix exponentials" problem. The
precision bound is the page's "entries specified to `poly(log(DK/ε))` bits", without which no
circuit whose size is bounded in `D`, `K` and `1/ε` could read the whole input: a circuit of
`s` gates reads at most `s` input positions, while instances of fixed `D`, `K` and `ε` have
encodings of unbounded length. Restricting the exponential to Hermitian matrices is the page's
too; the source's exponential problem takes any matrix with `‖M‖ ≤ k`, and only its
decomposition problem is Hermitian. -/
def Admissible (prec : Polynomial ℕ) (I : Instance) : Prop :=
  0 < I.dim ∧ 0 < I.accuracy ∧ I.entries.length = I.dim * I.dim ∧
    I.matrix.IsHermitian ∧ ‖I.matrix‖ ≤ (I.bound : ℝ) ∧
    ∀ q ∈ I.entries, ratBits q.1 ≤ prec.eval I.depthParam ∧
      ratBits q.2 ≤ prec.eval I.depthParam

/-- **Matrix exponentials and spectral decompositions in polynomial depth.** Fix a polynomial
`prec` bounding the bit length of the entries. For Hermitian input matrices with rational
entries of at most `prec(log D + log K + log ⌈1/ε⌉)` bits and operator norm at most `K`,
uniform families of bounded fan-in Boolean circuits, of depth polynomial in
`log D + log K + log ⌈1/ε⌉` and of size polynomial in `D + K + ⌈1/ε⌉`, output

* a matrix `E` with `‖E - exp H‖ ≤ ε`, and
* a pair of matrices `U`, `Λ` with `U` unitary, `Λ` diagonal with real diagonal entries, and
  `‖H - U Λ Uᴴ‖ ≤ ε`.

The decomposition's output list gives the two matrices one after the other: its first `D ^ 2`
pairs are the entries of `U`, row by row, and its last `D ^ 2` those of `Λ`. The norm throughout
is the operator norm induced by the Euclidean norm (`Matrix.Norms.L2Operator`), and `exp` is
`NormedSpace.exp` for that norm. A circuit's output is the values of its designated last gates
(`circuitOutput`).

Since the depth bound is a polynomial in `log D + log K + log ⌈1/ε⌉`, a dimension `D = 2 ^ p(n)`
with `K` and `1/ε` at most `2 ^ p(n)` gives depth polynomial in `n`.

The depth and size polynomials may depend on `prec`, which is what quantifying over it outside
the two assertions says. The precision bound is needed, not a convenience: a circuit of `s`
gates reads at most `s` of its input positions, so without it a size bounded in `D`, `K` and
`1/ε` would leave instances of fixed `D`, `K` and `ε` whose encodings the circuit cannot read
to the end, and two such instances differing only in unread positions would force the same
output for different exponentials.

The decomposition asks for a `U` that is exactly unitary with Gaussian-rational entries, which
is stronger than the orthogonalisation the source's sketch describes, since that needs square
roots; such a `U` exists, for instance through a Cayley transform of a rounded Hermitian
matrix, so the statement is not thereby out of reach.

The source states the two problems as problems in NC, over matrices with rational entries given
as pairs of integers in binary, and says that the error parameter needs as few as
`O(log(1/η))` bits, so that accuracies such as `2 ^ (-n)` are in reach. It gives for the
exponential the truncation of `exp(M) = 1 + M + M²/2 + ⋯` after a number of terms linear in
`k + log(1/η)`, and for the decomposition the composition of characteristic polynomials, null
spaces, orthogonalisation and root approximation in NC. Its statement of the decomposition
problem prints `‖M - U Λ U*‖ < η` for an input named `H`; the matrix meant is the input, as
here. The bounds above are this statement's reading of "in NC" for these problems in terms of
the dimension, the norm bound and the accuracy, as the page records; the source proves no
bound in this form.

Source: R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", Journal of the ACM 58(6)
(2011), arXiv:0907.4737v2, Section 2.4, the problems "Matrix exponentials" and "Spectral
decompositions" and the paragraphs around them. -/
theorem_wanted matrixExponential_and_spectralDecomposition_in_polynomial_depth
    (prec : Polynomial ℕ) :
    ComputesMatrixFunction (Admissible prec)
        (fun I out =>
          ‖matrixOfEntries I.dim out - NormedSpace.exp I.matrix‖ ≤ (I.accuracy : ℝ)) ∧
      ComputesMatrixFunction (Admissible prec)
        (fun I out =>
          out.length = 2 * (I.dim * I.dim) ∧
            (matrixOfEntries I.dim (out.take (I.dim * I.dim)) ∈
                Matrix.unitaryGroup (Fin I.dim) ℂ ∧
              (∀ i j, i ≠ j → matrixOfEntries I.dim (out.drop (I.dim * I.dim)) i j = 0) ∧
              (∀ i, (matrixOfEntries I.dim (out.drop (I.dim * I.dim)) i i).im = 0) ∧
              ‖I.matrix - matrixOfEntries I.dim (out.take (I.dim * I.dim)) *
                  matrixOfEntries I.dim (out.drop (I.dim * I.dim)) *
                  (matrixOfEntries I.dim (out.take (I.dim * I.dim))).conjTranspose‖ ≤
                (I.accuracy : ℝ)))

end WantedExt.TheoryOfComputation.MatrixExponentialsInPolynomialDepthWanted
