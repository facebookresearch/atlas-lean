/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log

@[expose] public section

universe u v

namespace Cslib.Crypto.Framework.ShoupGenericDlog

/-- Identification strings of length `n`. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- A query asks for the identity, the inverse of one `n`-bit word, or the composition of two
`n`-bit words. -/
inductive Query (n : ℕ) where
  | identity
  | inverse (a : Bits n)
  | compose (a b : Bits n)

/-- An adaptive oracle program making at most `q` calls. Continuations allow arbitrary
computation on identification strings; an invalid oracle argument receives `none`. -/
inductive Program (n N : ℕ) : ℕ → Type where
  | output {q : ℕ} (x : ZMod N) : Program n N q
  | call {q : ℕ} (request : Query n)
      (next : Option (Bits n) → Program n N q) : Program n N (q + 1)

/-- Decode only strings in the image of the identification map. -/
noncomputable def decode {G : Type u} {n : ℕ} (id : G ↪ Bits n)
    (a : Bits n) : Option G := by
  classical
  exact if h : ∃ x, id x = a then some (Classical.choose h) else none

/-- The identity, inverse, and composition oracle associated to an injective encoding. -/
noncomputable def blackBox {G : Type u} [Group G] {n : ℕ}
    (id : G ↪ Bits n) : Query n → Option (Bits n)
  | .identity => some (id 1)
  | .inverse a => (decode id a).map fun x => id x⁻¹
  | .compose a b =>
      match decode id a, decode id b with
      | some x, some y => some (id (x * y))
      | _, _ => none

/-- Execute a bounded program using only the supplied oracle. -/
def run {n N : ℕ} (B : Query n → Option (Bits n)) :
    {q : ℕ} → Program n N q → ZMod N
  | _, .output x => x
  | _, .call request next => run B (next (B request))

/-- Success in the existing discrete-logarithm experiment, with independent uniform
identification maps and an independent law of random coins. The algorithm receives the known
order and both input strings, and has no access to group elements. -/
noncomputable def success {G : Type u} [CommGroup G] [Fintype G]
    {S : Type v} (N n q : ℕ) [NeZero N]
    [Nonempty (G ↪ Bits n)] (g : G) (coins : PMF S)
    (A : ℕ → Bits n → Bits n → S → Program n N q) : ℝ := by
  classical
  exact Cslib.Crypto.Framework.winProb
    (coins.bind fun τ => Cslib.Crypto.PublicKey.Assumptions.dlogGame N g
      (fun h (id : G ↪ Bits n) =>
        run (blackBox id) (A N (id g) (id h) τ)))

/-- Shoup's generic discrete-logarithm lower bound, after A. V. Sutherland, *18.783 Elliptic
Curves*, Lecture 11 (MIT, 2013): https://math.mit.edu/classes/18.783/2013/LectureNotes11.pdf.
Theorem 11.1 there gives the strict finite bound, for queries on the input or previously
returned identifiers; §11.1 and Corollaries 11.3–11.5 give the complexity consequence for
success above 1/2 and prime order. The query model on arbitrary words, composite orders and
every positive success threshold are extensions made by this statement.

For a finite cyclic group of order `N`, `p` its largest prime divisor, independent uniform
injective `n`-bit encodings, and independent random coins, an algorithm making at
most `m - 4⌈log₂ N⌉` oracle calls succeeds with probability strictly less than `m²/(2p)`.
The budget comparison is in `ℤ`, so a negative budget admits no program.

The second conjunct states the constant-success consequence for families: as the largest
prime divisor tends to infinity, `sqrt p = O(q)`, equivalently `q = Ω(sqrt p)`.
The encoding lengths are `O(log N)`. The law of the coins is arbitrary; in particular it
includes uniform random bits. Nonempty encoding spaces ensure the random injection exists.
Generation and cardinality make success in `dlogGame` equivalent to recovering the exponent.
-/
theorem_wanted shoupGenericDlogLowerBound :
    (∀ (G : Type u) (S : Type v) [CommGroup G] [Fintype G]
      (N n q p C : ℕ) [NeZero N] [Nonempty (G ↪ Bits n)] (g : G)
      (hgen : ∀ x : G, x ∈ Subgroup.zpowers g)
      (hcard : Fintype.card G = N)
      (hp : p.Prime) (hpdvd : p ∣ N)
      (hmax : ∀ r : ℕ, r.Prime → r ∣ N → r ≤ p)
      (hbits : n ≤ C * Nat.clog 2 N)
      (coins : PMF S) (A : ℕ → Bits n → Bits n → S → Program n N q)
      (m : ℤ) (hbudget : (q : ℤ) ≤ m - 4 * (Nat.clog 2 N : ℤ)),
      success N n q g coins A < (m : ℝ) ^ 2 / (2 * (p : ℝ))) ∧
    (∀ (G : ℕ → Type u) (S : ℕ → Type v)
      [∀ k, CommGroup (G k)] [∀ k, Fintype (G k)]
      (N n q p : ℕ → ℕ) [∀ k, NeZero (N k)]
      [∀ k, Nonempty (G k ↪ Bits (n k))] (g : ∀ k, G k)
      (hgen : ∀ k (x : G k), x ∈ Subgroup.zpowers (g k))
      (hcard : ∀ k, Fintype.card (G k) = N k)
      (hp : ∀ k, (p k).Prime) (hpdvd : ∀ k, p k ∣ N k)
      (hmax : ∀ k r : ℕ, r.Prime → r ∣ N k → r ≤ p k)
      (hbits : Asymptotics.IsBigO Filter.atTop (fun k => (n k : ℝ))
        (fun k => (Nat.clog 2 (N k) : ℝ)))
      (hgrowth : Filter.Tendsto p Filter.atTop Filter.atTop)
      (coins : ∀ k, PMF (S k))
      (A : ∀ k, ℕ → Bits (n k) → Bits (n k) → S k → Program (n k) (N k) (q k))
      (ε : ℝ) (hε : 0 < ε)
      (hsuccess : ∀ᶠ k in Filter.atTop,
        ε ≤ success (N k) (n k) (q k) (g k) (coins k) (A k)),
      Asymptotics.IsBigO Filter.atTop (fun k => Real.sqrt (p k : ℝ))
        (fun k => (q k : ℝ)))

end Cslib.Crypto.Framework.ShoupGenericDlog
