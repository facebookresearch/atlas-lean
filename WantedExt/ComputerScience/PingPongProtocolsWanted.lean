/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Multiset.Basic

/-!
# Ping-pong protocols with at most one message variable per rule
-/

@[expose] public section

namespace Cslib.Security.PingPong

inductive TermSort where
  | randomness | key | symmetricKey | privateKey | publicKey | message

inductive Name where
  | attacker : Nat → Name
  | participant : Nat → Name

/-- Sorted terms; key subsorts embed into keys, and keys and randomness embed into messages. -/
inductive Term : TermSort → Type where
  | var (s : TermSort) : Nat → Term s
  | constant (s : TermSort) : Nat → Term s
  | name : Name → Term .randomness
  | ofSymmetricKey : Term .symmetricKey → Term .key
  | ofPrivateKey : Term .privateKey → Term .key
  | ofPublicKey : Term .publicKey → Term .key
  | ofKey : Term .key → Term .message
  | ofRandomness : Term .randomness → Term .message
  | start : Term .message
  | senc : Term .message → Term .symmetricKey → Term .randomness → Term .message
  | aenc : Term .message → Term .publicKey → Term .randomness → Term .message
  | sign : Term .message → Term .privateKey → Term .randomness → Term .message
  | sdec : Term .message → Term .symmetricKey → Term .message
  | adec : Term .message → Term .privateKey → Term .message
  | check : Term .message → Term .publicKey → Term .message

/-- Matching indices label the two constants of an asymmetric key pair. -/
inductive RootReduction : Term .message → Term .message → Prop where
  | sdec (m : Term .message) (k : Term .symmetricKey) (r : Term .randomness) :
      RootReduction (.sdec (.senc m k r) k) m
  | adec (m : Term .message) (k : Nat) (r : Term .randomness) :
      RootReduction
        (.adec (.aenc m (.constant .publicKey k) r) (.constant .privateKey k)) m
  | check (m : Term .message) (k : Nat) (r : Term .randomness) :
      RootReduction
        (.check (.sign m (.constant .privateKey k) r) (.constant .publicKey k)) m

/-- Plaintext constants in the rule grammar have key or message sort. -/
inductive ConstantSort where
  | key | symmetricKey | privateKey | publicKey | message

def Term.messageConstant : ConstantSort → Nat → Term .message
  | .key, n => .ofKey (.constant .key n)
  | .symmetricKey, n => .ofKey (.ofSymmetricKey (.constant .symmetricKey n))
  | .privateKey, n => .ofKey (.ofPrivateKey (.constant .privateKey n))
  | .publicKey, n => .ofKey (.ofPublicKey (.constant .publicKey n))
  | .message, n => .constant .message n

/-- Constructor chains; `R` is the sort of randomness variables or randomness names. -/
inductive Pattern (R : Type) where
  | messageVariable : Pattern R
  | constant : ConstantSort → Nat → Pattern R
  | start : Pattern R
  | senc : Pattern R → Nat → R → Pattern R
  | aenc : Pattern R → Nat → R → Pattern R
  | sign : Pattern R → Nat → R → Pattern R

def Pattern.randomness {R : Type} : Pattern R → List R
  | .messageVariable | .constant _ _ | .start => []
  | .senc p _ r | .aenc p _ r | .sign p _ r => r :: p.randomness

def Pattern.usesMessage {R : Type} : Pattern R → Prop
  | .messageVariable => True
  | .constant _ _ | .start => False
  | .senc p _ _ | .aenc p _ _ | .sign p _ _ => p.usesMessage

def Pattern.instantiate {R : Type} (m : Term .message) (random : R → Term .randomness) :
    Pattern R → Term .message
  | .messageVariable => m
  | .constant s n => .messageConstant s n
  | .start => .start
  | .senc p k r => .senc (p.instantiate m random) (.constant .symmetricKey k) (random r)
  | .aenc p k r => .aenc (p.instantiate m random) (.constant .publicKey k) (random r)
  | .sign p k r => .sign (p.instantiate m random) (.constant .privateKey k) (random r)

/-- Independent assignments rename both the message and randomness variables apart.
Message assignments include embedded keys and randomness. Equality is syntactic unifiability,
not equality modulo the destructor equations. -/
def UnifiableApart (u v : Pattern Nat) : Prop :=
  ∃ m₁ m₂ : Term .message, ∃ z₁ z₂ : Nat → Term .randomness,
    u.instantiate m₁ z₁ = v.instantiate m₂ z₂

/-- All channels are public; `newName` binds a participant randomness name. -/
inductive Process where
  | zero : Process
  | input : Nat → Term .message → Process → Process
  | output : Nat → Term .message → Process → Process
  | parallel : Process → Process → Process
  | replicate : Process → Process
  | newName : Nat → Process → Process

structure Rule where
  channel : Nat
  input : Pattern Nat
  fresh : List Nat
  output : Pattern Nat

def Rule.toProcess (b : Rule) : Process :=
  .replicate (.input b.channel (b.input.instantiate (.var .message 0) (.var .randomness))
    (b.fresh.foldr Process.newName
      (.output b.channel
        (b.output.instantiate (.var .message 0) (fun r => .name (.participant r))) .zero)))

/-- **Ping-pong protocols with at most one message variable per rule.** Define the class
`C_pp` of finite parallel families of replicated rules. Each branch receives exactly one
constructor-chain pattern on a public channel, generates fresh participant randomness, and
outputs one constructor-chain template on the same channel. Key subsorts embed into the general
key sort, and keys and randomness embed into messages. Plaintext constants retain their key or
message sort, including the distinction between the private and public keys of one key pair;
the message variable can be instantiated by embedded keys or randomness.
The only possible message variable is the fixed `x`, encoded by message variable `0`; it occurs
at most once in either chain and may be absent. Randomness variables in an input and names in
an output occur at most once. Every output name is freshly bound, and distinct branches on the
same channel have input patterns that are not unifiable after renaming their variables apart.
A multiset represents the outer finite parallel composition, so enumeration order is immaterial.
Fresh-name binders lie inside replication and input, giving new randomness on each execution.
The output's message variable must be bound by the input, the usual well-formedness condition
for these processes.

Source: Rémy Chrétien, Véronique Cortier and Stéphanie Delaune, *From security protocols to
pushdown automata*, ACM Transactions on Computational Logic 17(1), Article 3 (2015),
doi:10.1145/2811262, Section 2 and Definition 3.1. -/
def_wanted pingPongProtocols :
    {C : Set (Multiset Process) // ∀ P : Multiset Process, P ∈ C ↔
      ∃ branches : List Rule,
        P = (branches.map Rule.toProcess : Multiset Process) ∧
        (∀ b ∈ branches,
          b.input.randomness.Nodup ∧ b.output.randomness.Nodup ∧ b.fresh.Nodup ∧
          (∀ r ∈ b.output.randomness, r ∈ b.fresh) ∧
          (b.output.usesMessage → b.input.usesMessage)) ∧
        branches.Pairwise (fun b d =>
          b.channel = d.channel → ¬ UnifiableApart b.input d.input)}

end Cslib.Security.PingPong
