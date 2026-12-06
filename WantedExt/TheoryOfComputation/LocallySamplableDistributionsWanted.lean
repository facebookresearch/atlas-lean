/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Probability.PMF
public import MathlibExt.Computability.BinaryNatEncoding

@[expose] public section

set_option autoImplicit false

namespace Cslib.LocallySamplableDistributionsWanted

/-- A finite multi-stack machine with a read-only, randomly accessible Boolean oracle.
The address stack holds a binary natural number. At a read label, one oracle bit is
returned to the finite control; all address manipulation uses ordinary stack instructions. -/
structure RandomAccessMachine extends Turing.TM2ComputableAux Bool Bool where
  finiteAlphabet : ∀ k : tm.K, Finite (tm.Γ k)
  addressStack : tm.K
  addressAlphabet : tm.Γ addressStack ≃ Bool
  readLabel : tm.Λ → Option (tm.σ → Bool → tm.σ × tm.Λ)

/-- A configuration with the remaining statement exposed, so each primitive costs one step. -/
structure Configuration (M : RandomAccessMachine) where
  code : Option M.tm.Stmt
  state : M.tm.σ
  stk : (k : M.tm.K) → List (M.tm.Γ k)

/-- Execute one local primitive or one random-access read, recording the queried address. -/
def step (M : RandomAccessMachine) (r : ℕ → Bool)
    (c : Configuration M) : Configuration M × Option ℕ :=
  match c.code with
  | none => (c, none)
  | some (.push k f q) =>
      ({ c with
          code := some q
          stk := Function.update c.stk k (f c.state :: c.stk k) }, none)
  | some (.peek k f q) =>
      ({ c with code := some q, state := f c.state (c.stk k).head? }, none)
  | some (.pop k f q) =>
      ({ c with
          code := some q
          state := f c.state (c.stk k).head?
          stk := Function.update c.stk k (c.stk k).tail }, none)
  | some (.load f q) => ({ c with code := some q, state := f c.state }, none)
  | some (.branch f q₁ q₂) =>
      ({ c with code := some (if f c.state then q₁ else q₂) }, none)
  | some (.goto f) =>
      let l := f c.state
      match M.readLabel l with
      | none => ({ c with code := some (M.tm.m l) }, none)
      | some receive =>
          let j := Computability.decodeNat ((c.stk M.addressStack).map M.addressAlphabet)
          let v := receive c.state (r j)
          ({ c with code := some (.goto fun _ => v.2), state := v.1 }, some j)
  | some .halt => ({ c with code := none }, none)

/-- Run for at most the supplied number of primitive steps; return the output bit and
the adaptive read transcript only after halting with a singleton Boolean output. -/
def run (M : RandomAccessMachine) (r : ℕ → Bool) :
    ℕ → Configuration M → Option (Bool × List ℕ)
  | fuel, c =>
      match c.code with
      | none =>
          match (c.stk M.tm.k₁).map M.outputAlphabet with
          | [b] => some (b, [])
          | _ => none
      | some _ =>
          match fuel with
          | 0 => none
          | fuel + 1 =>
              let next := step M r c
              (run M r fuel next.1).map fun p => (p.1, next.2.toList ++ p.2)

/-- Interpret a finite seed as a read-only oracle, with zero padding outside its length. -/
def seedOracle (m : ℕ) (r : Fin m → Bool) (j : ℕ) : Bool :=
  if h : j < m then r ⟨j, h⟩ else false

/-- Evaluate an output bit from the canonically binary-encoded output length and index,
with random access to the seed. -/
def eval (M : RandomAccessMachine) (m : ℕ) (r : Fin m → Bool) (N i t : ℕ) :
    Option (Bool × List ℕ) :=
  run M (seedOracle m r) t
    { code := some (.goto fun _ => M.tm.main)
      state := M.tm.initialState
      stk := (Turing.initList M.tm
        ((MetaMathlibExt.BitstringEncoding.bitEncode (N, i)).map M.inputAlphabet.symm)).stk }

/-- The local-sampling predicates together with their operational specification. -/
structure LocalSamplingTheory where
  localSampler : (m : ℕ → ℕ) → (ℕ → ℕ) →
    ((N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)) → Prop
  locallySamplable : (ℕ → ℕ) → ((N : ℕ) → PMF (Fin N → Bool)) → Prop
  sampler_iff : ∀ (m t : ℕ → ℕ)
    (S : (N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)),
    localSampler m t S ↔
      ∃ M : RandomAccessMachine, ∀ N : ℕ,
        ∀ (r : Fin (m N) → Bool) (i : Fin N), ∃ qs : List ℕ,
          eval M (m N) r N i.val (t N) = some (S N r i, qs)
  distribution_iff : ∀ (t : ℕ → ℕ) (D : (N : ℕ) → PMF (Fin N → Bool)),
    locallySamplable t D ↔
      ∃ (m : ℕ → ℕ) (S : (N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)),
        localSampler m t S ∧ ∀ N : ℕ,
          D N = (Cslib.Probability.PMF.uniformOfFintype (Fin (m N) → Bool)).map (S N)
  read_bound : ∀ (M : RandomAccessMachine) (m : ℕ) (r : Fin m → Bool)
    (N i t : ℕ) (b : Bool) (qs : List ℕ),
    eval M m r N i t = some (b, qs) → qs.length ≤ t
  read_locality : ∀ (M : RandomAccessMachine) (m : ℕ) (r r' : Fin m → Bool)
    (N i t : ℕ) (b : Bool) (qs : List ℕ),
    eval M m r N i t = some (b, qs) →
      (∀ j ∈ qs, seedOracle m r j = seedOracle m r' j) →
        eval M m r' N i t = some (b, qs)
  uniform : ∃ C : ℕ, 0 < C ∧
    localSampler (fun N => N) (fun N => C * (N.size + 1)) (fun _ r => r) ∧
      locallySamplable (fun N => C * (N.size + 1))
        (fun N => Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool))
  keyed : ∀ (m t : ℕ → ℕ)
    (F : (N : ℕ) → (Fin (m N) → Bool) → Fin N → Bool),
    (∃ M : RandomAccessMachine, ∀ N : ℕ,
      ∀ (k : Fin (m N) → Bool) (i : Fin N), ∃ qs : List ℕ,
        eval M (m N) k N i.val (t N) = some (F N k i, qs)) →
      localSampler m t F ∧ locallySamplable t
        (fun N => (Cslib.Probability.PMF.uniformOfFintype (Fin (m N) → Bool)).map (F N))

/-- **Locally samplable distributions on truth tables.** Construct the local-sampling
predicates specified by `LocalSamplingTheory`: a sampler family outputs exactly `N` bits,
each evaluated from the encoded pair `(N, i)` in at most `t N` primitive steps with random
access to a uniform seed of arbitrary finite length `m N`. One finite machine evaluates
all output lengths, seeds and indices. The induced distribution is its pushforward of the
uniform seed distribution. Every execution reads at most `t N` seed coordinates, and its
output depends only on the coordinates in that execution's adaptive transcript.

The identity sampler induces the uniform distribution in `O(log N)` time, expressed by
the bound `C * (N.size + 1)` with one global constant `C`. The existing binary pair encoding
has length `2 * N.size + i.size + 1`, which is logarithmic for `i < N`. A keyed Boolean
function family with one `t N`-time random-access evaluator shared across all lengths,
keys and indices induces a `t`-locally samplable distribution when its key is uniform;
this includes pseudorandom function families and does not require pseudorandomness for
the sampling conclusion.

Taking `N = 2^n` gives truth tables of `n`-variable Boolean functions. The time function
is unrestricted; typical bounds use the integer part of `N^δ`, for a real exponent `δ`,
or a smaller bound. Local work uses Mathlib's finite multi-stack instructions, counted
individually; a seed read from the binary address stack is one additional primitive.
Outside the finite seed, reads return zero. No one-way-function assumption is needed
for these definitions or examples.

Source: Rahul Ilango, Hanlin Ren and Rahul Santhanam, "Robustness of Average-Case
Meta-Complexity via Pseudorandomness", STOC 2022, doi:10.1145/3519935.3520051. -/
def_wanted locallySamplableDistributions : LocalSamplingTheory

end Cslib.LocallySamplableDistributionsWanted
