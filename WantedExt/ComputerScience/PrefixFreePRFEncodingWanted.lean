/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Presampling
public import CSLibExt.Crypto.SymmetricKey.PRF
public import CSLibExt.Crypto.SymmetricKey.PrefixFreeEncoding

/-!
# A prefix-free PRF composed with a prefix-free encoding

M. Bellare, R. Canetti and H. Krawczyk, *Pseudorandom Functions Revisited: The Cascade
Construction and its Concrete Security*, FOCS 1996, pp. 514–523, Section 3.

The security notions use the supplied admissible classes of distinguisher families.
Since `OracleComp` does not model local running time, efficient query encoding is expressed
by closure of admissibility under `OracleComp.reindex`. For classes modelling efficient
adversaries, this closure is the obligation supplied by an efficiently computable encoding.
It is an explicit hypothesis, rather than an inference from a bound on oracle queries.
-/

@[expose] public section

namespace Cslib.Crypto.PrefixFreePRFEncoding

open Cslib.Crypto.Framework
open Cslib.Crypto.PRF (PRFSecure)
open Cslib.Crypto.SymmetricKey (IsBoundedPrefixFreeEncoding)

/-- Every run, for every coin value and consistent oracle, has no proper prefix between
queried block sequences. Equal queries may occur repeatedly.

Source: Bellare, Canetti and Krawczyk (FOCS 1996), Section 3. -/
def HasPrefixFreeQueries {X Y S : Type*} {ℓ : ℕ}
    (D : S → OracleComp {xs : List X // xs.length ≤ ℓ} Y Bool) : Prop :=
  ∀ s O, ∀ x ∈ (D s).queries O, ∀ y ∈ (D s).queries O,
    x.val <+: y.val → x = y

/-- **Prefix-free encoding removes the prefix-free adversary restriction.** Let `F n` be
a keyed function on block sequences of length at most `ℓ n`, secure against admissible
prefix-free distinguishers. If `pf n` is a bounded prefix-free message encoding and replacing
each query by its encoding preserves admissibility, then `F n k (pf n m)` is a PRF against
all admissible message distinguishers, with no prefix-free restriction on their queries.

The admissibility-closure hypothesis expresses the efficiency requirement in the relative
security interface of `PRFSecure`. The finite types and nonempty key, output and coin types
are required by its uniform-key and uniform-random-function experiments. Random functions
answer repeated queries consistently. The length bound may be zero.

Source: M. Bellare, R. Canetti and H. Krawczyk, *Pseudorandom Functions Revisited: The Cascade
Construction and its Concrete Security*, Proceedings of the 37th Annual Symposium on
Foundations of Computer Science (FOCS 1996), IEEE, 1996, pp. 514–523, Section 3. -/
theorem_wanted prfSecure_prefixFreeEncoding {K X M Y S : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] (ℓ : ℕ → ℕ)
    [∀ n, Fintype {xs : List (X n) // xs.length ≤ ℓ n}]
    [∀ n, DecidableEq {xs : List (X n) // xs.length ≤ ℓ n}]
    (F : (n : ℕ) → K n → {xs : List (X n) // xs.length ≤ ℓ n} → Y n)
    (pf : (n : ℕ) → M n → {xs : List (X n) // xs.length ≤ ℓ n})
    (hpf : ∀ n, IsBoundedPrefixFreeEncoding (ℓ n) (fun m => (pf n m).val))
    (AdmM : ((n : ℕ) → S n → OracleComp (M n) (Y n) Bool) → Prop)
    (AdmF : ((n : ℕ) → S n →
      OracleComp {xs : List (X n) // xs.length ≤ ℓ n} (Y n) Bool) → Prop)
    (hencode : ∀ D, AdmM D →
      AdmF (fun n s => OracleComp.reindex (pf n) (fun _ y => y) (D n s)))
    (hsec : PRFSecure F (fun D => AdmF D ∧ ∀ n, HasPrefixFreeQueries (D n))) :
    PRFSecure (fun n k m => F n k (pf n m)) AdmM

end Cslib.Crypto.PrefixFreePRFEncoding

end
