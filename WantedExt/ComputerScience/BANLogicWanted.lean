/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Defs

/-!
# The BAN logic of authentication

A specification of BAN syntax, logical postulates and protocol analysis, with the construction
of the least derivability relation deferred.
-/

public section

namespace Cslib.Security.SymbolicProtocols.BANWanted

universe u v w t

/-- Many-sorted BAN syntax; ciphertexts retain their originator. -/
inductive Formula (Principal : Type u) (Key : Type v) (Atom : Type w) where
  | atom (a : Atom)
  | conj (x y : Formula Principal Key Atom)
  | believes (p : Principal) (x : Formula Principal Key Atom)
  | sees (p : Principal) (x : Formula Principal Key Atom)
  | onceSaid (p : Principal) (x : Formula Principal Key Atom)
  | controls (p : Principal) (x : Formula Principal Key Atom)
  | fresh (x : Formula Principal Key Atom)
  | goodSharedKey (p q : Principal) (k : Key)
  | publicKey (p : Principal) (k : Key)
  | sharedSecret (p q : Principal) (secret : Formula Principal Key Atom)
  | encryptFrom (x : Formula Principal Key Atom) (k : Key) (origin : Principal)
  | combineWithSecret (x secret : Formula Principal Key Atom)

/-- Conjunction represents nonempty sets of formulas. Equivalence also identifies the two
endpoint orders of shared-key and shared-secret claims and respects every constructor. -/
inductive Formula.SynEquiv {Principal : Type u} {Key : Type v} {Atom : Type w} :
    Formula Principal Key Atom → Formula Principal Key Atom → Prop where
  | refl (x) : SynEquiv x x
  | symm {x y} : SynEquiv x y → SynEquiv y x
  | trans {x y z} : SynEquiv x y → SynEquiv y z → SynEquiv x z
  | assoc (x y z) : SynEquiv (.conj (.conj x y) z) (.conj x (.conj y z))
  | comm (x y) : SynEquiv (.conj x y) (.conj y x)
  | idem (x) : SynEquiv (.conj x x) x
  | swapSharedKey (p q : Principal) (k : Key) :
      SynEquiv (.goodSharedKey p q k) (.goodSharedKey q p k)
  | swapSharedSecret (p q : Principal) (x : Formula Principal Key Atom) :
      SynEquiv (.sharedSecret p q x) (.sharedSecret q p x)
  | conj {x x' y y'} : SynEquiv x x' → SynEquiv y y' → SynEquiv (.conj x y) (.conj x' y')
  | believes {p : Principal} {x y} : SynEquiv x y → SynEquiv (.believes p x) (.believes p y)
  | sees {p : Principal} {x y} : SynEquiv x y → SynEquiv (.sees p x) (.sees p y)
  | onceSaid {p : Principal} {x y} : SynEquiv x y → SynEquiv (.onceSaid p x) (.onceSaid p y)
  | controls {p : Principal} {x y} : SynEquiv x y → SynEquiv (.controls p x) (.controls p y)
  | fresh {x y} : SynEquiv x y → SynEquiv (.fresh x) (.fresh y)
  | sharedSecret {p q : Principal} {x y} :
      SynEquiv x y → SynEquiv (.sharedSecret p q x) (.sharedSecret p q y)
  | encryptFrom {k : Key} {r : Principal} {x y} :
      SynEquiv x y → SynEquiv (.encryptFrom x k r) (.encryptFrom y k r)
  | combineWithSecret {x x' y y'} : SynEquiv x x' → SynEquiv y y' →
      SynEquiv (.combineWithSecret x y) (.combineWithSecret x' y')

/-- No ciphertext occurs anywhere in the formula, including under modalities or in secrets. -/
def Formula.IsCleartext {Principal : Type u} {Key : Type v} {Atom : Type w} :
    Formula Principal Key Atom → Prop
  | .atom _ | .goodSharedKey .. | .publicKey .. => True
  | .conj x y | .combineWithSecret x y => x.IsCleartext ∧ y.IsCleartext
  | .believes _ x | .sees _ x | .onceSaid _ x | .controls _ x | .fresh x |
      .sharedSecret _ _ x => x.IsCleartext
  | .encryptFrom .. => False

/-- Closure under BAN postulates. `privateKeyOf` supplies the matching private key. -/
structure Postulates {Principal : Type u} {Key : Type v} {Atom : Type w}
    (privateKeyOf : Key → Key) (d : Set (Formula Principal Key Atom)) : Prop where
  congr : ∀ (x y : Formula Principal Key Atom), x.SynEquiv y → x ∈ d → y ∈ d
  messageMeaningSharedKey : ∀ (p q r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.goodSharedKey q p k)) ∈ d → (.sees p (.encryptFrom x k r)) ∈ d → r ≠ p →
    (.believes p (.onceSaid q x)) ∈ d
  messageMeaningPublicKey : ∀ (p q r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.publicKey q k)) ∈ d →
    (.sees p (.encryptFrom x (privateKeyOf k) r)) ∈ d → r ≠ p →
    (.believes p (.onceSaid q x)) ∈ d
  messageMeaningSharedSecret : ∀ (p q : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.sharedSecret q p y)) ∈ d → (.sees p (.combineWithSecret x y)) ∈ d →
    (.believes p (.onceSaid q x)) ∈ d
  nonceVerification : ∀ (p q : Principal) (x : Formula Principal Key Atom),
    (.believes p (.fresh x)) ∈ d → (.believes p (.onceSaid q x)) ∈ d → x.IsCleartext →
    (.believes p (.believes q x)) ∈ d
  jurisdiction : ∀ (p q : Principal) (x : Formula Principal Key Atom),
    (.believes p (.controls q x)) ∈ d → (.believes p (.believes q x)) ∈ d → (.believes p x) ∈ d
  seesConj : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.sees p (.conj x y)) ∈ d → (.sees p x) ∈ d ∧ (.sees p y) ∈ d
  seesCombined : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.sees p (.combineWithSecret x y)) ∈ d → (.sees p x) ∈ d
  seesSharedKey : ∀ (p q r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.goodSharedKey q p k)) ∈ d → (.sees p (.encryptFrom x k r)) ∈ d → r ≠ p →
    (.sees p x) ∈ d
  seesOwnPublicKey : ∀ (p r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.publicKey p k)) ∈ d → (.sees p (.encryptFrom x k r)) ∈ d → r ≠ p →
    (.sees p x) ∈ d
  seesInverseKey : ∀ (p q r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.publicKey q k)) ∈ d →
    (.sees p (.encryptFrom x (privateKeyOf k) r)) ∈ d → r ≠ p → (.sees p x) ∈ d
  freshConj : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.fresh x)) ∈ d →
    (.believes p (.fresh (.conj x y))) ∈ d ∧ (.believes p (.fresh (.conj y x))) ∈ d
  freshEncryptFrom : ∀ (p r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.fresh x)) ∈ d → (.believes p (.fresh (.encryptFrom x k r))) ∈ d
  freshCombined : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.fresh x)) ∈ d →
    (.believes p (.fresh (.combineWithSecret x y))) ∈ d ∧
      (.believes p (.fresh (.combineWithSecret y x))) ∈ d
  believesConj : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.believes p x) ∈ d → (.believes p y) ∈ d → (.believes p (.conj x y)) ∈ d
  believesConjParts : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.conj x y)) ∈ d → (.believes p x) ∈ d ∧ (.believes p y) ∈ d
  believesBelievesConjParts : ∀ (p q : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.believes q (.conj x y))) ∈ d →
    (.believes p (.believes q x)) ∈ d ∧ (.believes p (.believes q y)) ∈ d
  believesOnceSaidConjParts : ∀ (p q : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.onceSaid q (.conj x y))) ∈ d →
    (.believes p (.onceSaid q x)) ∈ d ∧ (.believes p (.onceSaid q y)) ∈ d

/-- Initial beliefs and observations of idealized messages received so far. -/
def AnalysisContext {Principal : Type u} {Key : Type v} {Atom : Type w}
    (initial : Set (Principal × Formula Principal Key Atom))
    (received : List (Principal × Formula Principal Key Atom)) : Set (Formula Principal Key Atom) :=
  {f | (∃ p x, (p, x) ∈ initial ∧ f = .believes p x) ∨
    ∃ p x, (p, x) ∈ received ∧ f = .sees p x}

/-- Idealization is an input to analysis, assigning a formula to each received message. -/
def IdealizedMessages {Principal : Type u} {Key : Type v} {Atom : Type w} {Message : Type t}
    (idealize : Message → Formula Principal Key Atom) (received : List (Principal × Message)) :
    List (Principal × Formula Principal Key Atom) :=
  received.map fun m => (m.1, idealize m.2)

/-- BAN derivability is the least postulate-closed extension of its hypotheses. Analysis succeeds
exactly when every requested final belief follows from the initial beliefs and observations. -/
structure Logic {Principal : Type u} {Key : Type v} {Atom : Type w} (privateKeyOf : Key → Key) where
  derives : Set (Formula Principal Key Atom) → Set (Formula Principal Key Atom)
  hypotheses : ∀ Γ, Γ ⊆ derives Γ
  postulates : ∀ Γ, Postulates privateKeyOf (derives Γ)
  least : ∀ Γ Δ, Γ ⊆ Δ → Postulates privateKeyOf Δ → derives Γ ⊆ Δ
  analyses : Set (Principal × Formula Principal Key Atom) →
    List (Principal × Formula Principal Key Atom) →
    Set (Principal × Formula Principal Key Atom) → Prop
  analyses_iff : ∀ initial received goals,
    analyses initial received goals ↔
      ∀ (p : Principal) (x : Formula Principal Key Atom), (p, x) ∈ goals →
        (.believes p x) ∈ derives (AnalysisContext initial received)

/-- **The BAN logic of authentication.** Construct the many-sorted logic `Logic` on `Formula`,
up to `Formula.SynEquiv`, with the message-meaning rules for shared keys, public keys and secrets,
cleartext nonce verification, jurisdiction, component observation and decryption, and forward
freshness rules.
Ciphertexts carry an originator; encrypted message meaning and decryption require that originator
to differ from the observer. Secret combinations are already idealized observations. The supplied
`privateKeyOf` identifies matching private keys. `Logic.hypotheses`, `Logic.postulates` and
`Logic.least` specify derivation from assumptions by these postulates. `Logic.analyses_iff`, with
`IdealizedMessages`, specifies protocol analysis from initial beliefs and idealized observations
to the principals' final beliefs.

Source: M. Burrows, M. Abadi and R. Needham, "A logic of authentication", ACM Transactions on
Computer Systems 8(1):18–36 (1990), §§2.1–2.2 and 2.4–2.5,
https://doi.org/10.1145/77648.77649. The non-self-origin convention is applied to both encrypted
message-meaning rules and all decryption rules; the nonce side condition excludes encryption at
every depth. Conjunction rules and ciphertext freshness are also explicit in the authors' SRC
Research Report 39, revised February 22, 1990, "Logical postulates", pp. 7–8. -/
def_wanted banLogic (Principal : Type u) (Key : Type v) (Atom : Type w) (privateKeyOf : Key → Key) :
    Logic (Principal := Principal) (Atom := Atom) privateKeyOf

end Cslib.Security.SymbolicProtocols.BANWanted
