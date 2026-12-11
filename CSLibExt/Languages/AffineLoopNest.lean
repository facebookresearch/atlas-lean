/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Finite.Basic

/-!
# Affine loop nests and polyhedral iteration domains

This is the integer model of static-control loop nests in Feautrier, *Dataflow Analysis of Array
and Scalar References*, International Journal of Parallel Programming 20 (1991), 23–53,
§§2.2–2.3, https://doi.org/10.1007/BF01407931. Each simple statement has a nonempty path of
surrounding loops and one textual position inside its innermost loop. Positions are sibling
indices in source order, so they are local to their enclosing loop. The leaf addresses form a
prefix-free family. Sequential order compares only the common outer coordinates before falling
back to textual order. The model does not infer domains or access functions from program text.
-/

@[expose] public section

namespace Cslib.Languages.AffineLoopNest

open scoped Matrix

/-- Integer coefficients for an affine map with `d` loop indices, `q` structure parameters,
and `k` output coordinates. The two matrices act on the indices and parameters separately.
Source: Feautrier (1991), §§2.2–2.3, in block form. -/
structure AffineCoefficients (q d k : ℕ) where
  /-- Coefficients of the loop indices. -/
  indexMatrix : Matrix (Fin k) (Fin d) ℤ
  /-- Coefficients of the structure parameters. -/
  parameterMatrix : Matrix (Fin k) (Fin q) ℤ
  /-- The constant vector. -/
  offset : Fin k → ℤ

/-- Evaluate the integer affine expression `A i + B p + c`.
Source: Feautrier (1991), §§2.2–2.3. -/
def AffineCoefficients.eval {q d k : ℕ} (f : AffineCoefficients q d k)
    (p : Fin q → ℤ) (i : Fin d → ℤ) : Fin k → ℤ :=
  f.indexMatrix *ᵥ i + f.parameterMatrix *ᵥ p + f.offset

/-- A simple statement enclosed by at least one loop. `loops` records the positions of the
surrounding loops from outermost to innermost. `position` is the statement's position among
its immediate siblings. The affine inequalities include both bounds and guards.
Source: Feautrier (1991), §2.3, operation coordinates and the existence predicate. Encoding
additional affine guards as rows follows the planned page's model. -/
structure Statement (q : ℕ) where
  /-- The ordered outer-to-inner loop path, using source sibling positions. -/
  loops : List ℕ
  /-- The modeled fragment contains only statements inside a loop. -/
  loops_nonempty : loops ≠ []
  /-- The position of the statement in its innermost loop body. -/
  position : ℕ
  /-- The number of affine inequalities. -/
  constraints : ℕ
  /-- The coefficients of the existence predicate for this statement. -/
  bounds : AffineCoefficients q loops.length constraints

/-- Integer iteration vectors satisfying every affine bound and guard at the fixed parameters
`p`, including equality on the boundary. Source: Feautrier (1991), §2.3, equation (2), with
affine guard rows as in the planned page. -/
def Statement.domain {q : ℕ} (s : Statement q) (p : Fin q → ℤ) : Set (Fin s.loops.length → ℤ) :=
  {i | ∀ a, 0 ≤ s.bounds.eval p i a}

/-- The statement's full source address: follow its enclosing loops, then the leaf position.
Lexicographic comparison of these source addresses gives textual order. This encodes the textual
order in Feautrier (1991), §2.3. -/
def Statement.sourceAddress {q : ℕ} (s : Statement q) : List ℕ :=
  s.loops ++ [s.position]

/-- The length of the longest common prefix of two outer-to-inner loop paths. Equal positions
below the first disagreement do not count as shared loops. Source: Feautrier (1991), §2.3,
the depth of the innermost common loop. -/
def commonOuterDepth (left right : List ℕ) : ℕ :=
  ((left.zip right).takeWhile fun pair ↦ pair.1 == pair.2).length

/-- Compare two iteration vectors by the common outer loop prefix. When those prefixes are
equal, compare their statements in textual order; local indices in different loop bodies
are not compared. Source: Feautrier (1991), §2.3, equations (3)–(4). -/
def Statement.precedes {q : ℕ} (s t : Statement q) (i : Fin s.loops.length → ℤ)
    (j : Fin t.loops.length → ℤ) : Prop :=
  let k := commonOuterDepth s.loops t.loops
  let xs := (List.ofFn i).take k
  let ys := (List.ofFn j).take k
  List.Lex (· < ·) xs ys ∨ (xs = ys ∧ List.Lex (· < ·) s.sourceAddress t.sourceAddress)

/-- An array reference is a read or a write. Source: Feautrier (1991), §2.1. -/
inductive AccessKind where
  | read
  | write
  deriving DecidableEq

/-- An array reference in `d` surrounding loops has an affine subscript map into the index
space of its named array. Source: Feautrier (1991), §2.2. -/
structure ArrayReference (q d : ℕ) {ArrayName : Type*} (rank : ArrayName → ℕ) where
  /-- The referenced array's identity. -/
  array : ArrayName
  /-- Whether the reference reads or writes the array. -/
  kind : AccessKind
  /-- Affine subscripts, with precisely the rank of this array. -/
  subscripts : AffineCoefficients q d (rank array)

/-- A finite static-control loop nest in this model. The simple statement leaves are distinct and
none is an ancestor of another. For each valid parameter vector, every statement's integer
iteration domain is finite. Each statement has finitely many typed array references.
The valid-parameter set and finite-domain requirement follow the planned page's model.
Source for operation coordinates and affine subscripts: Feautrier (1991), §§2.2–2.3. -/
structure Program (q n : ℕ) (ArrayName : Type*) where
  /-- The finite family of simple statements. -/
  statement : Fin n → Statement q
  /-- The source addresses are distinct simple-statement leaves. -/
  leafAddresses : ∀ ⦃s t⦄, s ≠ t →
    ¬ (statement s).sourceAddress.IsPrefix (statement t).sourceAddress
  /-- Admissible vectors of structure parameters. -/
  validParameters : Set (Fin q → ℤ)
  /-- Boundedness in the sense of finitely many integer points at each valid parameter vector. -/
  finiteDomain : ∀ p ∈ validParameters, ∀ s, ((statement s).domain p).Finite
  /-- The rank of each array. -/
  rank : ArrayName → ℕ
  /-- The number of array references for each statement. -/
  references : Fin n → ℕ
  /-- The indexed array references with the depth of their statement. -/
  reference : ∀ s, Fin (references s) → ArrayReference q (statement s).loops.length rank

/-- A dynamic instance at fixed parameters is a statement and an integer iteration vector in
its domain. Source: Feautrier (1991), §2.3, operation coordinates. -/
def Program.Instance {q n : ℕ} {ArrayName : Type*} (program : Program q n ArrayName)
    (p : Fin q → ℤ) : Type :=
  Σ s : Fin n, {i // i ∈ (program.statement s).domain p}

/-- Sequential order on dynamic statement instances at the same parameters.
Source: Feautrier (1991), §2.3, the sequencing predicate. -/
def Program.precedes {q n : ℕ} {ArrayName : Type*} (program : Program q n ArrayName)
    {p : Fin q → ℤ} (x y : program.Instance p) : Prop :=
  (program.statement x.1).precedes (program.statement y.1) x.2.val y.2.val

end Cslib.Languages.AffineLoopNest
