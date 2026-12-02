/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.BellantoniCookWanted

/-- A two-sorted Bellantoni–Cook function with `m` normal arguments (before the
semicolon) and `n` safe arguments (after it), all natural numbers read in binary. -/
abbrev BCFun (m n : ℕ) := (Fin m → ℕ) → (Fin n → ℕ) → ℕ

/-- The constant `0`, a `0`-ary initial function. -/
def bcZero : BCFun 0 0 := fun _ _ => 0

/-- Projections `π^{m,n}_j`: the `j`-th of the `m` normal arguments followed by
the `n` safe arguments. -/
def bcProj (m n : ℕ) (j : Fin (m + n)) : BCFun m n :=
  fun x y => Fin.append x y j

/-- Successors `S_i(; x) = 2 * x + i` for `i = 0, 1`. -/
def bcSucc (i : Fin 2) : BCFun 0 1 := fun _ y => 2 * y 0 + i.val

/-- Predecessor `P(; x) = ⌊x / 2⌋`. -/
def bcPred : BCFun 0 1 := fun _ y => y 0 / 2

/-- Conditional: `b` if `a` is even, `c` otherwise. -/
def bcCond : BCFun 0 3 := fun _ y => if Even (y 0) then y 1 else y 2

/-- Appending one more safe argument at the end of a safe-argument vector. -/
def bcSnoc {q : ℕ} (y : Fin q → ℕ) (v : ℕ) : Fin (q + 1) → ℕ :=
  Fin.append y (fun _ => v)

/-- The defining clauses of the Bellantoni–Cook algebra for a candidate class `C`:
the five initial functions belong to `C`, and `C` is closed under the two schemes
(safe composition and safe recursion on notation). Minimality ("smallest") is stated
separately as `BellantoniCookAlgebra.minimal`. -/
def BellantoniCookClauses (C : ∀ (m n : ℕ), Set (BCFun m n)) : Prop :=
  bcZero ∈ C 0 0 ∧
  (∀ (m n : ℕ) (j : Fin (m + n)), bcProj m n j ∈ C m n) ∧
  (∀ (i : Fin 2), bcSucc i ∈ C 0 1) ∧
  (bcPred ∈ C 0 1) ∧
  (bcCond ∈ C 0 3) ∧
  (∀ {p q m n : ℕ} {h : BCFun m n} {gs : Fin m → BCFun p 0}
    {ts : Fin n → BCFun p q},
    h ∈ C m n → (∀ k, gs k ∈ C p 0) → (∀ j, ts j ∈ C p q) →
    (fun x y => h (fun k => gs k x (fun i => nomatch i))
      (fun j => ts j x y)) ∈ C p q) ∧
  (∀ {p q : ℕ} {g : BCFun p q} {h : Fin 2 → BCFun (p + 1) (q + 1)}
    {f : BCFun (p + 1) q},
    g ∈ C p q → (∀ i, h i ∈ C (p + 1) (q + 1)) →
    (∀ x y, x 0 = 0 → f x y = g (Fin.tail x) y) →
    (∀ x y z i, x 0 = 2 * z + i.val → 0 < x 0 →
      f x y = h i (Fin.cons z (Fin.tail x))
        (bcSnoc y (f (Fin.cons z (Fin.tail x)) y))) →
    f ∈ C (p + 1) q)

/-- The Bellantoni–Cook safe-recursion function algebra: the smallest class of
two-sorted functions containing the initial functions and closed under safe
composition and safe recursion on notation. -/
structure BellantoniCookAlgebra where
  /-- The class: its member functions at each normal/safe arity. -/
  carrier : ∀ (m n : ℕ), Set (BCFun m n)
  /-- The carrier satisfies all defining clauses. -/
  closed : BellantoniCookClauses carrier
  /-- The carrier is the smallest such class. -/
  minimal : ∀ (C : ∀ (m n : ℕ), Set (BCFun m n)),
    BellantoniCookClauses C → ∀ (m n : ℕ) (f : BCFun m n),
      f ∈ carrier m n → f ∈ C m n

/-- **Bellantoni–Cook safe-recursion function algebra.** The smallest class `BC` of
two-sorted functions `f(x̃; ỹ)` on natural numbers (normal arguments before the
semicolon, safe ones after) containing the constant `0`, all projections, the two
successors `Sᵢ(; x) = 2x + i`, the predecessor `P(; x) = ⌊x/2⌋`, and the conditional
(`b` if `a` is even, `c` otherwise), and closed under safe composition (normal
positions filled only by functions with no safe arguments, so a safe argument never
reaches a normal position) and safe recursion on notation (the recursive value enters
only in safe position). Bellantoni and Cook showed this algebra is exactly the
polynomial-time functions.
Sources: S. Bellantoni and S. Cook, "A new recursion-theoretic characterization of the
polytime functions", Comput. Complexity 2 (1992) 97–110, doi:10.1007/BF01201998
(author-posted copy, §2, Theorems 3.3 and 4.2); A. S. Murawski and C.-H. L. Ong, "On an
interpretation of safe recursion in light affine logic", Theoret. Comput. Sci. 318 (2004)
197–223, doi:10.1016/j.tcs.2003.10.017 (§1). -/
def_wanted bellantoniCook : BellantoniCookAlgebra

end Cslib.BellantoniCookWanted
