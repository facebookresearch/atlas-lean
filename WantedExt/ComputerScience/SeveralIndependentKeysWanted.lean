/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.PRF
public import CSLibExt.Crypto.SymmetricKey.MultiKeyPRF
public import CSLibExt.Crypto.Framework.Advantage
public import Mathlib.Data.Nat.Log

/-!
# Several independent keys of a pseudorandom function

Time is measured on a finite random-access program: address-register operations and accesses
to address words or individual memory bits cost one step, as do reading one random bit and making
an oracle call. Oracle replies fill the designated output block. Random bits are presampled
independently; reading them is charged. A program must halt on every oracle and coin tape within
its budget.
This supplies execution semantics in addition to the framework's query-tree semantics.
Registers are global across memory banks. Named-bank bit and word accesses leave the active
bank unchanged, and address-word comparison costs one step. Static bank namespaces and register
names can be renamed to isolate simulation state without adding instructions to the adversary.
An evaluator call uses fresh, isolated registers and banks, preserves the caller's state except
for its output block, and charges its executed instructions plus one step and every copied bit.
Fresh workspace allocation and release cost one step together; no clearing of old memory is
performed. This is the unit-cost workspace convention used for the concrete reduction.

The logarithmic factor uses `Nat.clog 2 (max 2 q)`, the integer ceiling of the binary logarithm,
with the conventional lower bound one for zero or one query. The constant is universal.
-/

@[expose] public section

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.PRF Cslib.Crypto.Framework

abbrev Bits (n : ℕ) := Fin n → Bool

/-- A finite RAM instruction set with bit memory and address registers. -/
inductive Instruction where
  | halt
  | set (dst value : ℕ)
  | succ (dst : ℕ)
  | pred (dst : ℕ)
  | add (dst src : ℕ)
  | copy (dst src : ℕ)
  | less (dst left right : ℕ)
  | read (dst address : ℕ)
  | write (address src : ℕ)
  | readWord (dst address : ℕ)
  | writeWord (address src : ℕ)
  | branch (register zeroTarget nonzeroTarget : ℕ)
  | coin (dst : ℕ)
  | bank (region indexRegister : ℕ)
  | readBank (dst region indexRegister address : ℕ)
  | writeBank (region indexRegister address src : ℕ)
  | readBankWord (dst region indexRegister address : ℕ)
  | writeBankWord (region indexRegister address src : ℕ)
  | evaluate (callee : List Instruction)
      (keyRegion keyIndexRegister keyAddress inputAddress outputAddress : ℕ)
  | query (index inputAddress outputAddress : ℕ)

abbrev Program := List Instruction

/-- A bank of bit memory and address words. -/
structure MemoryBank where
  memory : ℕ → Bool := fun _ => false
  words : ℕ → ℕ := fun _ => 0

/-- Global registers, active and suspended banks, and execution counters. -/
structure Configuration extends MemoryBank where
  registers : ℕ → ℕ := fun _ => 0
  parameter : ℕ := 0
  steps : ℕ := 0
  pc : ℕ := 0
  bank : ℕ × ℕ := (0, 0)
  banks : ℕ × ℕ → MemoryBank := fun _ => {}
  coinPosition : ℕ := 0

/-- Read the contiguous block of `length` memory bits starting at `address`. -/
def readBlock (memory : ℕ → Bool) (address length : ℕ) : Bits length :=
  fun i => memory (address + i.val)

def writeBlock {length : ℕ} (memory : ℕ → Bool) (address : ℕ) (bits : Bits length) :
    ℕ → Bool :=
  fun i => if h : address ≤ i ∧ i < address + length then
    bits ⟨i - address, by omega⟩ else memory i

/-- Registers 0--3 contain the parameter, domain length, output length, and instance count. -/
def initial (n Q b k : ℕ) (memory : ℕ → Bool := fun _ => false) : Configuration :=
  { registers := fun i => [n, b, k, Q].getD i 0, memory := memory, parameter := n }

/-- Access a named bank without changing the active bank. -/
def getBank (c : Configuration) (index : ℕ × ℕ) : MemoryBank :=
  if index = c.bank then c.toMemoryBank else c.banks index

def putBank (c : Configuration) (index : ℕ × ℕ) (value : MemoryBank) : Configuration :=
  if index = c.bank then { c with memory := value.memory, words := value.words }
  else { c with banks := Function.update c.banks index value }

/-- One unit-cost instruction; calls, oracle queries and halting are handled by `execute`. -/
def localStep (instruction : Instruction) (coins : List Bool) (c : Configuration) :
    Configuration :=
  let next := { c with pc := c.pc + 1, steps := c.steps + 1 }
  match instruction with
  | .set dst value => { next with registers := Function.update c.registers dst value }
  | .succ dst => { next with registers := Function.update c.registers dst (c.registers dst + 1) }
  | .pred dst => { next with registers := Function.update c.registers dst (c.registers dst - 1) }
  | .add dst src =>
      { next with
        registers := Function.update c.registers dst (c.registers dst + c.registers src) }
  | .copy dst src => { next with registers := Function.update c.registers dst (c.registers src) }
  | .less dst left right =>
      { next with
        registers := Function.update c.registers dst
          (if c.registers left < c.registers right then 1 else 0) }
  | .read dst address =>
      { next with
        registers := Function.update c.registers dst
          (if c.memory (c.registers address) then 1 else 0) }
  | .write address src =>
      { next with
        memory := Function.update c.memory (c.registers address)
          (c.registers src != 0) }
  | .readWord dst address =>
      { next with
        registers := Function.update c.registers dst (c.words (c.registers address)) }
  | .writeWord address src =>
      { next with words := Function.update c.words (c.registers address) (c.registers src) }
  | .branch register zeroTarget nonzeroTarget =>
      { next with pc := if c.registers register = 0 then zeroTarget else nonzeroTarget }
  | .coin dst =>
      { next with
        registers := Function.update c.registers dst
          (if coins.getD c.coinPosition false then 1 else 0)
        coinPosition := c.coinPosition + 1 }
  | .bank region indexRegister =>
      let index := (region, c.registers indexRegister)
      if index = c.bank then next else
        { next with
          bank := index
          memory := (c.banks index).memory
          words := (c.banks index).words
          banks := Function.update c.banks c.bank c.toMemoryBank }
  | .readBank dst region indexRegister address =>
      { next with
        registers := Function.update c.registers dst
          (if (getBank c (region, c.registers indexRegister)).memory (c.registers address)
            then 1 else 0) }
  | .writeBank region indexRegister address src =>
      let index := (region, c.registers indexRegister)
      let value := getBank c index
      putBank next index
        { value with
          memory := Function.update value.memory (c.registers address) (c.registers src != 0) }
  | .readBankWord dst region indexRegister address =>
      { next with
        registers := Function.update c.registers dst
          ((getBank c (region, c.registers indexRegister)).words (c.registers address)) }
  | .writeBankWord region indexRegister address src =>
      let index := (region, c.registers indexRegister)
      let value := getBank c index
      putBank next index
        { value with words := Function.update value.words (c.registers address) (c.registers src) }
  | .halt | .query _ _ _ | .evaluate _ _ _ _ _ _ => c

/-- Execute at most `fuel` RAM steps. `none` records a timeout or an invalid instance index.
Halting consumes no step. Falling off the end of the finite program halts.
`evaluate` copies a key and input into a fresh oracle-free execution, then copies its output
back. Its cost is the callee's actual instruction count plus `1 + b + 2 * k`. -/
def execute (program : Program) (Q b k : ℕ) (coins : List Bool) :
    ℕ → Configuration → OracleComp (Fin Q × Bits b) (Bits k) (Option Configuration)
  | fuel, c =>
    match program.getD c.pc .halt with
    | .halt => .pure (some c)
    | instruction =>
      match fuel with
      | 0 => .pure none
      | fuel + 1 =>
        match instruction with
        | .query index inputAddress outputAddress =>
          if h : c.registers index < Q then
            .liftBind (⟨c.registers index, h⟩, readBlock c.memory (c.registers inputAddress) b)
              fun answer => execute program Q b k coins fuel
                { c with
                  pc := c.pc + 1
                  steps := c.steps + 1
                  memory := writeBlock c.memory (c.registers outputAddress) answer }
          else .pure none
        | .evaluate callee keyRegion keyIndexRegister keyAddress inputAddress outputAddress =>
          let transferCost := 1 + b + 2 * k
          if transferCost ≤ fuel + 1 then
            let key := readBlock (getBank c (keyRegion, c.registers keyIndexRegister)).memory
              (c.registers keyAddress) k
            let input := readBlock c.memory (c.registers inputAddress) b
            let workspace := initial c.parameter 0 b k
              (writeBlock (writeBlock (fun _ => false) 0 key) k input)
            match (execute callee 0 b k coins (fuel + 1 - transferCost)
                { workspace with coinPosition := c.coinPosition }).run
                  (fun query => Fin.elim0 query.1) with
            | none => .pure none
            | some evaluated =>
              execute program Q b k coins (fuel + 1 - transferCost - evaluated.steps)
                { c with
                  pc := c.pc + 1
                  steps := c.steps + transferCost + evaluated.steps
                  coinPosition := evaluated.coinPosition
                  memory := writeBlock c.memory (c.registers outputAddress)
                    (readBlock evaluated.memory 0 k) }
          else .pure none
        | instruction => execute program Q b k coins fuel (localStep instruction coins c)
termination_by fuel _ => fuel
decreasing_by all_goals omega

/-- The Boolean query tree of a program; acceptance is the bit at address zero. -/
def denote (program : Program) (n Q b k r t : ℕ) (coins : Bits r) :
    OracleComp (Fin Q × Bits b) (Bits k) Bool :=
  PFunctor.FreeM.bind (execute program Q b k (List.ofFn coins) t (initial n Q b k))
    fun result => .pure ((result.map (fun c => c.memory 0)).getD false)

/-- A worst-case execution-time bound, including consumption of the random tape. -/
def RunsWithin (program : Program) (n Q b k r t : ℕ) : Prop :=
  ∀ (coins : Bits r) (oracle : Fin Q × Bits b → Bits k), ∃ c,
    (execute program Q b k (List.ofFn coins) t (initial n Q b k)).run oracle = some c ∧
      c.coinPosition ≤ r

/-- The total query bound is the framework's bound along every adaptive path. -/
def QueryBounded (program : Program) (n Q b k r t q : ℕ) : Prop :=
  ∀ coins, FreeM.IsQueryBounded q (denote program n Q b k r t coins)

/-- Remove the unique instance index to reuse the single-key PRF experiment. -/
def singleTree {b k : ℕ} :
    OracleComp (Fin 1 × Bits b) (Bits k) Bool → OracleComp (Bits b) (Bits k) Bool
  | .pure result => .pure result
  | .liftBind query continuation =>
      .liftBind query.2 fun answer => singleTree (continuation answer)

/-- Deterministic evaluation of `F` in at most `T` actual RAM steps, without an oracle. -/
def EvaluatesWithin (program : Program) (n b k T : ℕ) (F : Bits k → Bits b → Bits k) : Prop :=
  ∀ key input, ∃ c,
    (execute program 0 b k [] T
      (initial n 0 b k (writeBlock (writeBlock (fun _ => false) 0 key) k input))).run
        (fun query => Fin.elim0 query.1) = some c ∧
      c.coinPosition = 0 ∧ readBlock c.memory 0 k = F key input

/-- The source's cost of sampling keys, evaluating `F`, and maintaining a lazy function table. -/
def simulationCost (Q b k q T : ℕ) : ℕ :=
  Q * k + q * T + q * (k + b) * Nat.clog 2 (max 2 q)

/-- The supremum of single-key advantages under the stated query and execution-time budgets. -/
noncomputable def bestSingleAdvantage (n b k q t : ℕ) (F : Bits k → Bits b → Bits k) : ℝ :=
  sSup {ε | ∃ (program : Program) (r : ℕ), RunsWithin program n 1 b k r t ∧
    QueryBounded program n 1 b k r t q ∧
    ε = prfAdvantage F (fun coins => singleTree (denote program n 1 b k r t coins))}

def PolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n

/-- Uniform polynomial-time indexed-oracle distinguishers with polynomially many random bits. -/
def MultiPPT (Q b k r : ℕ → ℕ)
    (D : (n : ℕ) → Bits (r n) → OracleComp (Fin (Q n) × Bits (b n)) (Bits (k n)) Bool) : Prop :=
  PolynomiallyBounded r ∧ ∃ (program : Program) (t : Polynomial ℕ), ∀ n,
    RunsWithin program n (Q n) (b n) (k n) (r n) (t.eval n) ∧
    D n = denote program n (Q n) (b n) (k n) (r n) (t.eval n)

/-- Uniform polynomial-time single-oracle distinguishers with polynomially many random bits, in the
existing PRF signature (the unique instance index removed by `singleTree`). -/
def SinglePPT (b k r : ℕ → ℕ)
    (D : (n : ℕ) → Bits (r n) → OracleComp (Bits (b n)) (Bits (k n)) Bool) : Prop :=
  PolynomiallyBounded r ∧ ∃ (program : Program) (t : Polynomial ℕ), ∀ n,
    RunsWithin program n 1 (b n) (k n) (r n) (t.eval n) ∧
    D n = fun coins => singleTree (denote program n 1 (b n) (k n) (r n) (t.eval n) coins)

/-- **Several independent PRF keys, concrete security and its asymptotic consequence.**
For `F` mapping `k`-bit keys and `b`-bit inputs to `k`-bit outputs, computed by an oracle-free
program in at most `T` steps (`EvaluatesWithin`), and `Q` independent uniform keys, a
distinguisher that halts within `t` steps on every oracle and `r`-bit coin tape (`RunsWithin`)
and makes at most `q` queries in total has advantage at most `Q * ε`, where `ε` is the best
single-key advantage with at most `q` queries and time at most
`t + c * (Qk + qT + q(k+b) ⌈log₂ max(2, q)⌉)`.
The constant `c` is independent of all lengths, programs, and budgets. There is also a
single-key distinguisher with these resources whose advantage times `Q` bounds the
original advantage, including when `Q = 0` or `k = 0`, where the two worlds coincide.
For polynomial lengths and instance counts, an efficiently evaluated PRF
secure against the uniform polynomial-time class `SinglePPT` is jointly pseudorandom
against `MultiPPT`. The polynomially bounded instance count is computable uniformly in
polynomial time; this supplies the count to the uniform reduction. Security quantifies over
every polynomial coin-length bound, so the
reduction's additional random bits remain covered by the assumption.

Source: M. Bellare, R. Canetti and H. Krawczyk, *Pseudorandom Functions Revisited: The Cascade
Construction and its Concrete Security*, FOCS 1996, pp. 514–523, full-version Lemma 3.3.
The RAM convention and the lower-bounded integer logarithm specify the concrete cost model.
The source states the concrete bound for `m ≥ 1` keys, with time measured in its own RAM model;
the source does not prove the asymptotic statement. `Cslib.Crypto.PRF.multiKey_prf_of_prf`
proves the query-bounded hybrid without running time.
-/
theorem_wanted severalIndependentKeys :
    (∃ c : ℕ, 0 < c ∧
      ∀ (n Q b k r t q T : ℕ) (F : Bits k → Bits b → Bits k)
        (evaluator adversary : Program),
        EvaluatesWithin evaluator n b k T F →
        RunsWithin adversary n Q b k r t → QueryBounded adversary n Q b k r t q →
        let budget := t + c * simulationCost Q b k q T
        let adv := prfAdvantage (Cslib.Crypto.PRF.multiKey F Q) (denote adversary n Q b k r t)
        (∃ (reduction : Program) (coins : ℕ),
          RunsWithin reduction n 1 b k coins budget ∧
          QueryBounded reduction n 1 b k coins budget q ∧
          adv ≤ (Q : ℝ) * prfAdvantage F
            (fun tape => singleTree (denote reduction n 1 b k coins budget tape))) ∧
        adv ≤ (Q : ℝ) * bestSingleAdvantage n b k q budget F) ∧
    (∀ (Q b k : ℕ → ℕ) (F : (n : ℕ) → Bits (k n) → Bits (b n) → Bits (k n)),
      PolynomiallyBounded Q → Cslib.Complexity.IsPolyTime Q →
      PolynomiallyBounded b → PolynomiallyBounded k →
      (∃ (evaluator : Program) (T : Polynomial ℕ), ∀ n,
        EvaluatesWithin evaluator n (b n) (k n) (T.eval n) (F n)) →
      (∀ r : ℕ → ℕ, PRFSecure F (SinglePPT b k r)) →
      ∀ r : ℕ → ℕ, PRFSecure (fun n => Cslib.Crypto.PRF.multiKey (F n) (Q n)) (MultiPPT Q b k r))

end Cslib.Crypto.SeveralIndependentKeys

end
