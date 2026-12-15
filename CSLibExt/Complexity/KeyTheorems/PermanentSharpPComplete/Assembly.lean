/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Defs
public import CSLibExt.Computability.Complexity.CountingCookLevin.SatCount
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.MapFirst
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Assembling `#P`-completeness from one oracle query

`sharpPComplete_of_parts`: a function `f` in `#P` is `#P`-complete once every `#P` function has a
parsimonious polynomial-time reduction to dense CNF formulas and there is a polynomial-time map
`E` from encoded formulas to queries whose `f`-value is congruent to
`4 ^ numLits φ * satCount V φ` modulo `2 ^ (2 * numLits φ + V + 1)`, given polynomial-time
machines that read the counting statistics of a formula, extract the first oracle answer and
slice the bits of a binary natural number. The oracle machine makes one query.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.DenseSAT
open Cslib.Complexity.CountingCookLevin (satCount)

/-- **Fewer than $2^{V+1}$ satisfying assignments.** For every $V \in \mathbb{N}$ and every
dense CNF formula $\varphi$, the number of assignments of $V$ variables that satisfy $\varphi$ is
less than $2^{V + 1}$. -/
theorem satCount_lt (V : ℕ) (φ : CNF) : satCount V φ < 2 ^ (V + 1) := by
  have h : satCount V φ ≤ 2 ^ V := by
    unfold satCount
    calc Set.ncard {a : Fin V → Bool | cnfSat φ (List.ofFn a)}
        ≤ Set.ncard (Set.univ : Set (Fin V → Bool)) := Set.ncard_le_ncard (Set.subset_univ _)
      _ = 2 ^ V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp
  have : 2 ^ V < 2 ^ (V + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- **Recovering the count from the sliced answer.** For natural numbers $a, s, X, W$, if
$a \equiv 4^X s \pmod{2^{2X + W}}$ and $s < 2^W$, then $\lfloor a / 4^X \rfloor \bmod 2^W = s$. -/
theorem div_mod_eq_of_mod_eq {a s X W : ℕ} (h : a % 2 ^ (2 * X + W) = (4 ^ X * s) % 2 ^ (2 * X + W))
    (hs : s < 2 ^ W) : (a / 4 ^ X) % 2 ^ W = s := by
  have h4 : (4 : ℕ) ^ X = 2 ^ (2 * X) := by rw [pow_mul]; norm_num
  rw [h4] at h ⊢
  rw [pow_add] at h
  have hpos : 0 < 2 ^ (2 * X) := by positivity
  have key : a % (2 ^ (2 * X) * 2 ^ W) / 2 ^ (2 * X) = (2 ^ (2 * X) * s) % (2 ^ (2 * X) * 2 ^ W) /
      2 ^ (2 * X) := by rw [h]
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mul_div_cancel_left _ hpos,
    Nat.mod_eq_of_lt hs] at key
  exact key

/-- **`#P`-completeness from a parsimonious reduction and a one-query encoding.** Let $f$ be a
function from bitstrings to natural numbers in $\#P$. For a dense CNF formula $\varphi$ write
$\mathrm{enc}\,\varphi$ for its dense encoding, $X_\varphi$ for its number of literal slots, and
$1^n$ for $n$ copies of the bit true. Suppose that:
* every $g \in \#P$ has a polynomial-time map sending each bitstring $x$ to
  $\mathrm{enc}\,\varphi_x$ for a nonempty dense CNF formula $\varphi_x$ whose clauses all have
  one common length $V$ and with $\mathrm{satCount}\ V\ \varphi_x = g(x)$;
* $E$ is a polynomial-time map on bitstrings such that, for every nonempty dense CNF formula
  $\varphi$ whose clauses all have length $V$,
  $f(E(\mathrm{enc}\,\varphi)) \equiv 4^{X_\varphi} \cdot \mathrm{satCount}\ V\ \varphi
  \pmod{2^{2 X_\varphi + V + 1}}$;
* $\mathrm{stats}$ is a polynomial-time map on bitstrings with
  $\mathrm{stats}(\mathrm{enc}\,\varphi) = 1^{2 X_\varphi}\, 0\, 1^{V + 1}$ for every such
  $\varphi$;
* $\mathrm{firstAns}$ sends lists of pairs of a bitstring and a natural number to natural
  numbers, with $\mathrm{firstAns}([(q, a)]) = a$ for all $q, a$, and the map
  $(x, h) \mapsto (x, \mathrm{bin}(\mathrm{firstAns}(h)))$ is polynomial-time, where
  $\mathrm{bin}$ is the binary encoding of natural numbers;
* the first projection from pairs of a bitstring and such a list to bitstrings is
  polynomial-time;
* $\mathrm{slice}$ is a polynomial-time map from pairs of bitstrings to natural numbers with
  $\mathrm{slice}(1^{2X}\, 0\, 1^{W}, \mathrm{bin}(a)) = \lfloor a / 4^X \rfloor \bmod 2^W$ for all
  $X, W, a \in \mathbb{N}$.

Then $f$ is $\#P$-complete. -/
theorem sharpPComplete_of_parts (f : List Bool → ℕ) (hf : f ∈ SharpP)
    (hred : ∀ g ∈ SharpP, ∃ red : List Bool → List Bool, IsPolyTime red ∧ ∀ x, ∃ (φ : CNF) (V : ℕ),
      red x = encodeCNF φ ∧ φ ≠ [] ∧ (∀ c ∈ φ, c.length = V) ∧ satCount V φ = g x)
    (E : List Bool → List Bool) (hE : IsPolyTime E)
    (hEf : ∀ (φ : CNF) (V : ℕ), φ ≠ [] → (∀ c ∈ φ, c.length = V) →
      f (E (encodeCNF φ)) % 2 ^ (2 * numLits φ + (V + 1)) =
        (4 ^ numLits φ * satCount V φ) % 2 ^ (2 * numLits φ + (V + 1)))
    (stats : List Bool → List Bool) (hstats : IsPolyTime stats)
    (hstatsφ : ∀ (φ : CNF) (V : ℕ), φ ≠ [] → (∀ c ∈ φ, c.length = V) →
      stats (encodeCNF φ) =
        List.replicate (2 * numLits φ) true ++ false :: List.replicate (V + 1) true)
    (firstAns : List (List Bool × ℕ) → ℕ)
    (hfirst : ∀ q a, firstAns [(q, a)] = a)
    (hans : IsPolyTime (fun p : List Bool × List (List Bool × ℕ) =>
      (p.1, Computability.encodeNat (firstAns p.2))))
    (hfst : IsPolyTime (Prod.fst : List Bool × List (List Bool × ℕ) → List Bool))
    (slice : List Bool × List Bool → ℕ) (hslice : IsPolyTime slice)
    (hsliceφ : ∀ X W a, slice (List.replicate (2 * X) true ++ false :: List.replicate W true,
      Computability.encodeNat a) = (a / 4 ^ X) % 2 ^ W) :
    SharpPComplete f := by
  refine ⟨hf, fun g hg => ?_⟩
  obtain ⟨red, hredP, hredx⟩ := hred g hg
  have hER : IsPolyTime (E ∘ red) := hredP.comp hE
  obtain ⟨qE, hqE⟩ := IsPolyTime.length_bound hER
  let nextQ : List Bool × List (List Bool × ℕ) → List Bool := (E ∘ red) ∘ Prod.fst
  let mid : List Bool × List Bool → List Bool × List Bool := fun p => ((stats ∘ red) p.1, p.2)
  let final : List Bool × List (List Bool × ℕ) → ℕ :=
    slice ∘ mid ∘ fun p => (p.1, Computability.encodeNat (firstAns p.2))
  refine ⟨1, qE, nextQ, final, hfst.comp hER, ?_, fun x => ?_⟩
  · exact (hans.comp (IsPolyTime.map_fst (hredP.comp hstats))).comp hslice
  · obtain ⟨φ, V, hx, hne, hlen, hcount⟩ := hredx x
    have hq : (nextQ (x, [])).length ≤ qE.eval x.length := hqE x
    simp only [Polynomial.eval_one, evalOracle, hq, ite_true]
    change g x = slice ((stats (red x)),
      Computability.encodeNat (firstAns [(E (red x), f (E (red x)))]))
    rw [hfirst, hx, hstatsφ φ V hne hlen, hsliceφ, ← hcount]
    exact (div_mod_eq_of_mod_eq (hEf φ V hne hlen) (satCount_lt V φ)).symm

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
