/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.SeparationLogic.ResourceAlgebra
public import Mathlib.Data.Set.Insert

public section

namespace Cslib.ResourceAlgebra

/-- Compose a resource with an optional frame; the adjoined `1` represents no frame. -/
def mulFrame {M : Type*} [Mul M] (a : M) (c : WithOne M) : M :=
  WithOne.recOneCoe a (fun c => a * c) c

/-- **Frame-preserving updates.** In a [resource algebra](resource-algebras.md) $M$, an element $a$
has a *frame-preserving update* to a set $B \subseteq M$, written $a \rightsquigarrow B$, if

$$\forall c^? \in M^?.\ \mathcal{V}(a \cdot c^?) \Rightarrow \exists b \in B.\ \mathcal{V}(b \cdot
c^?),$$

and $a \rightsquigarrow b$ abbreviates $a \rightsquigarrow \{b\}$. Here $c^?=\bot$ means there is no
frame; the witness $b\in B$ may depend on the frame.

Source: R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, "Iris from the
ground up: a modular foundation for higher-order concurrent separation logic", *Journal of
Functional Programming* 28, e20, 2018, open access <https://doi.org/10.1017/S0956796818000151>,
Section 2.1, Figure 3 and the discussion of frame-preserving updates, and Figure 4 (rule
GHOST-UPDATE). -/
def_wanted framePreservingUpdates (M : Type*) [ResourceAlgebra M] :
    { updates : (M → Set M → Prop) × (M → M → Prop) //
      (∀ (a : M) (B : Set M), updates.1 a B ↔
        ∀ c : WithOne M, Valid (mulFrame a c) →
          ∃ b ∈ B, Valid (mulFrame b c)) ∧
      (∀ a b : M, updates.2 a b ↔ updates.1 a {b}) }

end Cslib.ResourceAlgebra
