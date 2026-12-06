/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.HashFunction
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace Cslib.Crypto.ShoupComposition

open Cslib.Crypto.Framework

/-- Fixed-length bit strings. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Public masks indexed by the valuations used in a positive-length cascade. -/
abbrev Masks (b t : ℕ) := Fin (Nat.log 2 t + 1) → Bits b

/-- The initial chaining value is part of the input. -/
abbrev Input (b s t : ℕ) := Bits b × (Fin t → Bits s)

def xor {b : ℕ} (x y : Bits b) : Bits b := fun j => Bool.xor (x j) (y j)

/-- Zero extension permits segment evaluation with natural-number indices. -/
def maskAt {b t : ℕ} (κ : Masks b t) (a : ℕ) : Bits b :=
  if h : a < Nat.log 2 t + 1 then κ ⟨a, h⟩ else fun _ => false

def blockAt {b s t : ℕ} (x : Input b s t) (j : ℕ) : Bits s :=
  if h : j < t then x.2 ⟨j, h⟩ else fun _ => false

/-- Starting after step `start`, evaluate `len` consecutive compression steps. -/
def segment {k b s t : ℕ} (H : HashFamily (Bits k) (Bits (b + s)) (Bits b))
    (key : Bits k) (κ : Masks b t) (x : Input b s t) (start len : ℕ) (h : Bits b) :
    Bits b :=
  (List.range len).foldl (fun state j =>
    H.hash key (Fin.append
      (xor state (maskAt κ (padicValNat 2 (start + j + 1))))
      (blockAt x (start + j)))) h

/-- One compression key and an independent uniform vector of public masks. -/
noncomputable def cascade {k b s t : ℕ}
    (H : HashFamily (Bits k) (Bits (b + s)) (Bits b)) :
    HashFamily (Bits k × Masks b t) (Input b s t) (Bits b) where
  gen := H.gen.bind fun key =>
    (Cslib.Probability.PMF.uniformOfFintype (Masks b t)).map fun κ => (key, κ)
  hash key x := segment H key.1 key.2 x 0 t x.1

def encodeInput {b s t : ℕ} (x : Input b s t) : List Bool :=
  List.ofFn x.1 ++ (List.ofFn x.2).flatMap List.ofFn

def encodeKey {k b t : ℕ} (key : Bits k × Masks b t) : List Bool :=
  List.ofFn key.1 ++ (List.ofFn key.2).flatMap List.ofFn

/-- Program the masks at the set bits of the guessed one-based step, in increasing order.
At a pivot, the compression input is supplied by `u`; the intervening segment uses
only masks at smaller valuations, which have already been assigned. -/
def programMasks {k b s t : ℕ}
    (H : HashFamily (Bits k) (Bits (b + s)) (Bits b))
    (key : Bits k) (x : Input b s t) (i : Fin t) (u : Masks b t) : Masks b t :=
  (List.ofFn fun a : Fin (Nat.log 2 t + 1) => a).foldl (fun κ a =>
    if (i.val + 1).testBit a.val then
      let pivot := (i.val + 1) / 2 ^ a.val * 2 ^ a.val
      let start := pivot - 2 ^ a.val
      let h := if start = 0 then x.1 else
        H.hash key (Fin.append (maskAt u (padicValNat 2 start)) (blockAt x (start - 1)))
      Function.update κ a
        (xor (segment H key κ x start (pivot - start - 1) h) (u a))
    else κ) u

/-- The adversary's coins, an independent guessed step, and independent random bit strings. -/
abbrev ReductionCoins (R : Type*) (b t : ℕ) := R × (Fin t × Masks b t)

/-- The committed compression target is independent of the key. After receiving the key,
the reduction programs the masks, calls the cascade adversary once, and extracts its
compression input at the guessed step. -/
noncomputable def reduction {k b s t : ℕ} {R : Type*} [NeZero t]
    (H : HashFamily (Bits k) (Bits (b + s)) (Bits b))
    (A : TCRAdversary (Bits k × Masks b t) (Input b s t) R) :
    TCRAdversary (Bits k) (Bits (b + s)) (ReductionCoins R b t) where
  coins := A.coins.bind fun r =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin t × Masks b t)).map fun p => (r, p)
  commit r := Fin.append (maskAt r.2.2 (padicValNat 2 (r.2.1.val + 1)))
    (blockAt (A.commit r.1) r.2.1.val)
  find key r :=
    let κ := programMasks H key (A.commit r.1) r.2.1 r.2.2
    let x := A.find (key, κ) r.1
    Fin.append
      (xor (segment H key κ x 0 r.2.1.val x.1)
        (maskAt κ (padicValNat 2 (r.2.1.val + 1))))
      (blockAt x r.2.1.val)

/-- **Shoup's XOR-masking composition theorem.** A target collision-resistant compression
family from `b + s` bits to `b` bits, with `s ≥ 1`, yields a target collision-resistant
family on `(h₀, m₁, …, mₜ)` for positive `t`. Step `i` masks the previous chaining value
with the public mask at the 2-adic valuation of `i`. The cascade uses one base key and
`⌊log₂ t⌋ + 1` independent uniform `b`-bit masks. It compresses `b + ts` bits to `b`,
uses `k + b(⌊log₂ t⌋ + 1)` key bits, and `reduction` achieves at least the cascade
advantage divided by `t`.

The framework's asymptotic notion is relative to explicit admissible classes. Here the
cascade class is nonempty and `hred` requires closure under the displayed reduction;
`htPoly` bounds the number of steps polynomially in the security parameter. The reduction
uses bounded segment evaluations and one call to the original adversary, rather than an
unrestricted existential compression adversary. Efficiency of the base family and the
intended adversary classes is external to `HashFamily` and `TargetCollisionResistant`.

Sources: V. Shoup, "A Composition Theorem for Universal One-Way Hash Functions",
EUROCRYPT 2000, LNCS 1807; I. Haitner, T. Holenstein, O. Reingold, S. Vadhan and H. Wee,
"Inaccessible Entropy II: IE Functions and Universal One-Way Hashing",
Theory of Computing 16 (2020). -/
theorem_wanted shoupComposition (k b s t : ℕ → ℕ) [ht : ∀ n, NeZero (t n)]
    (hs : ∀ n, 1 ≤ s n) (htPoly : ∃ p : Polynomial ℕ, ∀ n, t n ≤ p.eval n)
    (H : (n : ℕ) → HashFamily (Bits (k n)) (Bits (b n + s n)) (Bits (b n)))
    (R : ℕ → Type*) [∀ n, Nonempty (R n)]
    (AdmCascade : ((n : ℕ) →
      TCRAdversary (Bits (k n) × Masks (b n) (t n)) (Input (b n) (s n) (t n)) (R n)) → Prop)
    (AdmStep : ((n : ℕ) → TCRAdversary (Bits (k n)) (Bits (b n + s n))
      (ReductionCoins (R n) (b n) (t n))) → Prop)
    (hAdm : ∃ A, AdmCascade A)
    (hred : ∀ A, AdmCascade A → AdmStep (fun n => reduction (H n) (A n)))
    (hH : TargetCollisionResistant H (fun n => ReductionCoins (R n) (b n) (t n)) AdmStep) :
    (∀ n (key : Bits (k n) × Masks (b n) (t n))
        (x : Input (b n) (s n) (t n)) (i : Fin (t n)),
      padicValNat 2 (i.val + 1) < Nat.log 2 (t n) + 1 ∧
      segment (H n) key.1 key.2 x 0 (i.val + 1) x.1 =
        (H n).hash key.1 (Fin.append
          (xor (segment (H n) key.1 key.2 x 0 i.val x.1)
            (maskAt key.2 (padicValNat 2 (i.val + 1)))) (x.2 i))) ∧
    (∀ n (key : Bits (k n) × Masks (b n) (t n)) (x : Input (b n) (s n) (t n)),
      (encodeInput x).length = b n + t n * s n ∧
      b n < (encodeInput x).length ∧
      (List.ofFn ((cascade (H n)).hash key x)).length = b n ∧
      (encodeKey key).length = k n + b n * (Nat.log 2 (t n) + 1)) ∧
    (∀ n (A : TCRAdversary (Bits (k n) × Masks (b n) (t n))
        (Input (b n) (s n) (t n)) (R n)),
      tcrAdvantage (cascade (H n)) A / (t n : ℝ) ≤
        tcrAdvantage (H n) (reduction (H n) A)) ∧
    TargetCollisionResistant (fun n => cascade (H n)) R AdmCascade

end Cslib.Crypto.ShoupComposition

end
