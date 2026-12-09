/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.UniversalHashing
public import CSLibExt.Computability.Complexity.ReadOnceBranchingProgram
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace Cslib.NisanGeneratorWanted

abbrev Block (b : ℕ) := Fin b → Bool

abbrev Seed (b : ℕ) (H : Finset (Block b → Block b)) (k : ℕ) :=
  Block b × (Fin k → {h // h ∈ H})

noncomputable def seedInformationLength (b : ℕ) (H : Finset (Block b → Block b))
    (k : ℕ) : ℝ :=
  (b : ℝ) + (k : ℝ) * Real.logb 2 (H.card : ℝ)

/-- **Nisan's generator.** Let `X = {0,1}^b` and let `H` be a nonempty finite family of
functions `X → X`. Pairwise independence means that for distinct `x,y` and every `u,v`,
exactly a `1 / |X|²` fraction of the hashes send `(x,y)` to `(u,v)`, as stated by `hpair`.
The generator is the family of maps from seeds `(x,h₁,…,hₖ)` to blocks indexed by
`β₁…βₖ`, with `false` preceding `true` and the first bit selecting the first split.
It is defined by `G₀(x) = x` and
`Gⱼ(x;h₁,…,hⱼ) = Gⱼ₋₁(x;h₂,…,hⱼ) ‖ Gⱼ₋₁(h₁(x);h₂,…,hⱼ)`;
the two halves reuse the same remaining hashes. Equivalently, its block at `β₁…βₖ`
is `hₖ^βₖ(…h₂^β₂(h₁^β₁(x)))`, where each exponent selects identity or one application.
There are `2^k` blocks of `b` bits. The seed's information length is
`seedInformationLength b H k = b + k log₂ |H|`; this convention does not specify a
fixed-width binary encoding when `|H|` is not a power of two.

Sources: N. Nisan, "Pseudorandom Generators for Space-Bounded Computation",
Combinatorica 12(4) (1992); S. P. Vadhan, "Pseudorandomness", Foundations and Trends in
Theoretical Computer Science 7(1–3) (2012). -/
public def_wanted nisanGenerator (b : ℕ) (H : Finset (Block b → Block b))
    (hH : H.Nonempty)
    (hpair : ∀ x y : Block b, x ≠ y → ∀ u v : Block b,
      (H.filter fun h => h x = u ∧ h y = v).card * (2 ^ b) ^ 2 = H.card) :
    {G : (k : ℕ) → Seed b H k → (Fin k → Bool) → Block b //
      (∀ (s : Seed b H 0) (β : Fin 0 → Bool), G 0 s β = s.1) ∧
      (∀ (k : ℕ) (x : Block b) (h : Fin (k + 1) → {f // f ∈ H})
          (bit : Bool) (β : Fin k → Bool),
        G (k + 1) (x, h) (Fin.cons bit β) =
          G k ((if bit then (h 0).val x else x), Fin.tail h) β) ∧
      (∀ (k : ℕ) (x : Block b) (h : Fin k → {f // f ∈ H}) (β : Fin k → Bool),
        G k (x, h) β =
          (List.ofFn fun i : Fin k => (β i, (h i).val)).foldl
            (fun y p => if p.1 then p.2 y else y) x)}

end Cslib.NisanGeneratorWanted
