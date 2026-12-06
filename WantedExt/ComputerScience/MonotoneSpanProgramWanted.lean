/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Cslib.Crypto.Protocols.SecretSharing.Defs

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Matrix

/-- **Monotone span programs and linear secret sharing.** Over a finite field, give each
party an ordered matrix block with `d + 1` columns. A finite coalition accepts exactly when
its rows span the first coordinate vector. Acceptance is monotone, and uniform randomness
in the remaining `d` coordinates gives ordered matrix-vector shares. Every recombination
vector giving the target reconstructs the secret; unauthorized joint views are independent
of the secret. Programs are equivalent precisely when their full joint share distributions
agree for every secret, even if their randomness dimensions differ.

Here `d` counts random coordinates, so the page's positive column count is `d + 1`.
Parties may have zero rows. Lists retain row order and allow comparison of share laws for
programs with different row counts.

Sources: Amos Beimel, *Secret-Sharing Schemes: A Survey*, Coding and Cryptology,
LNCS 6639, Springer, 2011, pp. 11–46, §3.5, Definition 4 and Claim 2;
Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, §22.5.2, Definitions 22.21–22.23 and Construction 22.2. -/
theorem_wanted linearSecretSharingOfMonotoneSpanProgram
    {F Party : Type*} [Field F] [Fintype F] (d : ℕ) (rows : Party → ℕ)
    (matrix : (p : Party) → Matrix (Fin (rows p)) (Fin (d + 1)) F) :
    let accepts : Finset Party → Prop := fun S =>
      Pi.single 0 1 ∈ Submodule.span F
        (Set.range fun i : Σ p : S, Fin (rows p) => matrix i.1 i.2)
    let shares : (Fin d → F) → F → Party → List F := fun ρ z p =>
      List.ofFn (matrix p *ᵥ Fin.cons z ρ)
    let law : F → PMF (Party → List F) := fun z =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin d → F)).map (fun ρ => shares ρ z)
    let equivalent : (e : ℕ) → (rows' : Party → ℕ) →
        ((p : Party) → Matrix (Fin (rows' p)) (Fin (e + 1)) F) → Prop :=
      fun e rows' matrix' => ∀ z,
        law z = (Cslib.Probability.PMF.uniformOfFintype (Fin e → F)).map
          (fun ρ p => List.ofFn (matrix' p *ᵥ Fin.cons z ρ))
    Monotone accepts ∧
    (∀ S : Finset Party, accepts S ↔
      ∃ c : (Σ p : S, Fin (rows p)) → F,
        ∑ i, c i • matrix i.1 i.2 = Pi.single 0 1) ∧
    (∃ scheme : Scheme F (Fin d → F) Party (List F),
      scheme.gen = Cslib.Probability.PMF.uniformOfFintype (Fin d → F) ∧
      scheme.share = shares ∧
      (∀ S : Finset Party, scheme.authorized S ↔ accepts S) ∧
      (∀ (S : Finset Party) (c : (Σ p : S, Fin (rows p)) → F),
        (∑ i, c i • matrix i.1 i.2) = Pi.single 0 1 →
        ∀ (z : F) (ρ : Fin d → F),
          ∑ i, c i * (scheme.share ρ z i.1).getD i.2.val 0 = z) ∧
      (∀ (e : ℕ) (rows' : Party → ℕ)
          (matrix' : (p : Party) → Matrix (Fin (rows' p)) (Fin (e + 1)) F),
        equivalent e rows' matrix' ↔ ∀ z : F,
          scheme.shareDist z = (Cslib.Probability.PMF.uniformOfFintype (Fin e → F)).map
            (fun ρ p => List.ofFn (matrix' p *ᵥ Fin.cons z ρ))))

end Cslib.Crypto.Protocols.SecretSharing

end
