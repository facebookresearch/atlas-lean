/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Basic
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Conditional Levin–Kolmogorov complexity and the gap problem GapMcKtP

A timed universal machine `TimedUniversalMachine` is a finite binary multi-stack Turing machine
`BinaryMachine` with two simulation guarantees: every partial recursive code compiles to it with
constant additive program-length overhead, and every finite binary multi-stack machine compiles
to it with near-linear time overhead. `Kt U` gives the conditional Levin–Kolmogorov complexity
`Kt(x | z)` of such a machine, the least cost `|p| + ⌈log₂ t⌉` of a program `p` that outputs `x`
on auxiliary input `z` within a positive budget of `t` steps, together with the YES and NO sets
of the gap promise problem `GapMcKtP` for any strictly separated thresholds.

A program outputting `x` exists for every `x` and `z`: the code of the constant function with
value `x` compiles to one (`exists_outputsWithin`). So the set of costs is a nonempty set of
natural numbers, and its infimum is attained and is a lower bound for every cost.

## References

* Yanyi Liu and Rafael Pass, "Characterizing Derandomization Through Hardness of
  Levin-Kolmogorov Complexity", *CCC 2022*, ECCC TR22-084,
  <https://eccc.weizmann.ac.il/report/2022/084/>, Definitions 2.1–2.2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.GapMcKtPWanted

structure BinaryMachine extends Turing.TM2ComputableAux Bool Bool where
  stackAlphabetFinite : ∀ k : tm.K, Fintype (tm.Γ k)

def BinaryMachine.outputsWithin (M : BinaryMachine) (p z x : List Bool) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm
    ((Kolmogorov.pairDescribe p z).map M.inputAlphabet.symm)
    (some (x.map M.outputAlphabet.symm)) t)

structure TimedUniversalMachine where
  machine : BinaryMachine
  universal : ∀ c : Nat.Partrec.Code, ∃ compile : List Bool → List Bool,
    Computable compile ∧ (∃ overhead : ℕ, ∀ p, (compile p).length ≤ p.length + overhead) ∧
      ∀ p z x, x ∈ Kolmogorov.run c (Kolmogorov.pairDescribe p z) ↔
        ∃ t : ℕ, 0 < t ∧ machine.outputsWithin (compile p) z x t
  timedUniversal : ∀ M : BinaryMachine, ∃ compile : List Bool → List Bool,
    Computable compile ∧ ∃ overhead a : ℕ, 0 < a ∧
      (∀ p, (compile p).length ≤ p.length + overhead) ∧
      (∀ p z x,
        (∃ k : ℕ, 0 < k ∧ M.outputsWithin p z x k) ↔
          ∃ t : ℕ, 0 < t ∧ machine.outputsWithin (compile p) z x t) ∧
      (∀ (p z x : List Bool) (k : ℕ), 0 < k → M.outputsWithin p z x k →
        machine.outputsWithin (compile p) z x
          (a * (k + p.length + z.length + 1) * Nat.clog 2 (k + p.length + z.length + 2)))

structure GapThresholds where
  yes : ℕ → ℝ
  no : ℕ → ℝ
  lengths : Set ℕ
  separated : ∀ n ∈ lengths, yes n < no n

noncomputable def logarithmicThresholds (γ : ℝ) : GapThresholds where
  yes n := γ * Real.logb 2 n
  no n := (n : ℝ) - 1
  lengths := {n | 0 < n ∧ γ * Real.logb 2 n < (n : ℝ) - 1}
  separated _ hn := hn.2

structure KtData where
  complexity : List Bool → List Bool → ℕ
  GapMcKtP : GapThresholds → Set (List Bool × List Bool) × Set (List Bool × List Bool)

-- Every timed universal machine outputs every binary string `x` on every auxiliary input `z`
-- within some positive budget, from some program: by `TimedUniversalMachine.universal`, the code
-- of the constant function with value `x` compiles to such a program.
private theorem exists_outputsWithin (U : TimedUniversalMachine) (x z : List Bool) :
    ∃ p : List Bool, ∃ t : ℕ, 0 < t ∧ U.machine.outputsWithin p z x t := by
  obtain ⟨compile, -, -, h⟩ := U.universal (Nat.Partrec.Code.const (Encodable.encode x))
  obtain ⟨t, ht, hout⟩ := (h [] z x).1 (by
    simp [Kolmogorov.run, Nat.Partrec.Code.eval_const, Encodable.encodek])
  exact ⟨compile [], t, ht, hout⟩

/-- **Conditional Levin–Kolmogorov complexity and its gap promise problem.** Fix a
`TimedUniversalMachine U`. Its underlying machine is a finite multi-stack Turing machine:
all stack alphabets, labels, and internal states are finite, and its input and output alphabets
are identified with `Bool`. The input is `Kolmogorov.pairDescribe p z = 1^|p| 0 p z`.
`U.machine.outputsWithin p z x t` means that, for some `s ≤ t`, exactly `s` invocations of
`U.machine.tm.step` take `initList` of the encoded input to `haltList` of the encoded output
`x`. This final configuration has no next label, the initial internal state, and empty
stacks except for the output stack. Time counts these concrete transitions.

For each partial recursive code, `U.universal` supplies a computable compiler independent of
`z`, with constant additive program-length overhead, preserving exactly the eventual outputs
of `Kolmogorov.run c (Kolmogorov.pairDescribe p z)`. Separately, `U.timedUniversal` supplies,
for every finite binary multi-stack machine `M`, a computable compiler and constants `b,a`
with `a > 0`, preserving eventual outputs and satisfying `|compile p| ≤ |p| + b` and
`M.outputsWithin p z x k → U.machine.outputsWithin (compile p) z x
  (a * (k + |p| + |z| + 1) * Nat.clog 2 (k + |p| + |z| + 2))` for `k > 0`.
Each counted transition executes a fixed finite statement; the displayed bound is
near-linear in `k + |p| + |z|`.

The returned complexity is the attained minimum
`Kt(x | z) = min {p.length + Nat.clog 2 t | 0 < t ∧ U.machine.outputsWithin p z x t}`:
for every `x,z` a successful positive-time description attains it, and it is at most the cost
of every such description. Here `Nat.clog 2 t` is `⌈log₂ t⌉` for positive integer budgets.

For real thresholds `T.yes,T.no`, strictly separated at every admissible length in `T.lengths`,
the returned `GapMcKtP T` has YES set exactly the pairs `(x,z)` with equal lengths,
`x.length ∈ T.lengths`, and `Kt(x | z) ≤ T.yes x.length`; its NO set is exactly the equal-length
admissible pairs with `T.no x.length ≤ Kt(x | z)`. The promise is the union of these two sets,
so intermediate complexities and inadmissible pairs are outside the promise. Taking all
lengths recovers the unrestricted problem whenever separation holds at every length.

For any real constant `γ`, the case of interest is `GapMcKtP (logarithmicThresholds γ)`, with
`T.yes n = γ * log₂ n` and `T.no n = (n : ℝ) - 1`, restricted to positive lengths at which
`γ * log₂ n < (n : ℝ) - 1`. The logarithm and subtraction in these thresholds are real-valued;
no logarithm is rounded before multiplying by `γ`.

Source: Yanyi Liu and Rafael Pass, "Characterizing Derandomization Through Hardness of
Levin-Kolmogorov Complexity", *CCC 2022*, ECCC TR22-084,
<https://eccc.weizmann.ac.il/report/2022/084/>. Definitions 2.1–2.2 use a fixed universal machine
with polynomial simulation overhead. The paired-input multi-stack model, clean halt and near-linear
simulation bound are assumptions here, not guarantees of the paper. The admissible length set
restricts the paper’s promise. -/
noncomputable def Kt (U : TimedUniversalMachine) :
    { d : KtData //
      (∀ x z : List Bool,
        (∃ p : List Bool, ∃ t : ℕ, 0 < t ∧ U.machine.outputsWithin p z x t ∧
          d.complexity x z = p.length + Nat.clog 2 t) ∧
        (∀ (p : List Bool) (t : ℕ), 0 < t → U.machine.outputsWithin p z x t →
          d.complexity x z ≤ p.length + Nat.clog 2 t)) ∧
      (∀ (T : GapThresholds) (x z : List Bool),
        ((x, z) ∈ (d.GapMcKtP T).1 ↔
          x.length = z.length ∧ x.length ∈ T.lengths ∧
            (d.complexity x z : ℝ) ≤ T.yes x.length) ∧
        ((x, z) ∈ (d.GapMcKtP T).2 ↔
          x.length = z.length ∧ x.length ∈ T.lengths ∧
            T.no x.length ≤ (d.complexity x z : ℝ))) } :=
  let cost : List Bool → List Bool → Set ℕ := fun x z =>
    {c | ∃ p : List Bool, ∃ t : ℕ, 0 < t ∧ U.machine.outputsWithin p z x t ∧
      c = p.length + Nat.clog 2 t}
  ⟨{ complexity := fun x z => sInf (cost x z)
     GapMcKtP := fun T =>
       ({q | q.1.length = q.2.length ∧ q.1.length ∈ T.lengths ∧
            ((sInf (cost q.1 q.2) : ℕ) : ℝ) ≤ T.yes q.1.length},
        {q | q.1.length = q.2.length ∧ q.1.length ∈ T.lengths ∧
            T.no q.1.length ≤ ((sInf (cost q.1 q.2) : ℕ) : ℝ)}) },
   ⟨fun x z => by
      have hne : (cost x z).Nonempty := by
        obtain ⟨p, t, ht, hout⟩ := exists_outputsWithin U x z
        exact ⟨_, p, t, ht, hout, rfl⟩
      obtain ⟨p, t, ht, hout, hc⟩ := Nat.sInf_mem hne
      exact ⟨⟨p, t, ht, hout, hc⟩, fun p t ht hout => Nat.sInf_le ⟨p, t, ht, hout, rfl⟩⟩,
    fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩⟩

end Cslib.GapMcKtPWanted
