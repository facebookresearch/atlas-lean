/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.PRF
public import CSLibExt.Crypto.Framework.Presampling
import Mathlib.Logic.Equiv.Set

/-!
# Pseudorandom coins derived from a pseudorandom function

At parameter $n$, let $F_n$ have $N(n)$-bit keys, inputs and outputs. An injective padding into
$N(n)$ bits lets it supply the first $\ell(n) \le N(n)$ output bits as coins for each request of
length less than $N(n)$. For every adaptive experiment with uniform coins in a finite nonempty
set, the advantage against the ideal lazy random function is exactly the PRF advantage of the
simulation that pads each query and truncates each answer. Consequently, relative to any PRF
distinguisher class against which $F$ is secure, the advantage is negligible for experiments
whose simulations belong to that class.

The key observation is that the retained bit coordinates `(pad w, i)` are distinct for distinct
pairs `(w, i)`. Restricting a uniform Boolean-valued table to these coordinates gives a uniform
request-to-coins table. The lazy oracle uses the same entry for repeated requests.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
  version 0.6, January 2023, Sections 4.4.1–4.4.2 (Attack Game 4.2 and lazy random functions)
  and Section 4.4.4 (Theorem 4.8, the fixed-query analogue).
  https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf
* Oded Goldreich, *Two Remarks Concerning the Goldwasser-Micali-Rivest Signature Scheme*,
  Advances in Cryptology — CRYPTO ’86, LNCS 263, Springer, 1987, pp. 104–110, Section 3,
  p. 107 (stateless derivation by a PRF in the signature application; the node-name technique
  is credited there to Leonid Levin). https://doi.org/10.1007/3-540-47721-7_8
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Crypto.Framework Cslib.Probability.PMF

local notation "Bits" => (fun n : ℕ => Fin n → Bool)
local notation "Request" => (fun n : ℕ => Subtype (fun w : List Bool => List.length w < n))

/-- Restricting a uniform table to an embedded set of coordinates discards an independent factor. -/
private theorem uniform_map_restrict {I J A : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A] (e : I ↪ J) :
    (uniformOfFintype (J → A)).map (fun f => f ∘ e) = uniformOfFintype (I → A) := by
  classical
  let C := (Set.range e)ᶜ
  let split : I ⊕ C ≃ J :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let tables : (J → A) ≃ (I → A) × (C → A) :=
    (Equiv.arrowCongr split.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow I C A)
  calc
    _ = (uniformOfFintype ((I → A) × (C → A))).map Prod.fst := by
      rw [← uniformOfFintype_map_equiv tables, PMF.map_comp]
      rfl
    _ = _ := by
      rw [show (Prod.fst : (I → A) × (C → A) → I → A) = (fun p => id p.1) from rfl,
        uniformOfFintype_map_fst, PMF.map_id]

private theorem uniform_map_padded_prefix {N ℓ : ℕ} [Fintype (Request N)] (hℓ : ℓ ≤ N)
    (pad : Request N ↪ Bits N) :
    (uniformOfFintype (Bits N → Bits N)).map (fun f w i => f (pad w) (Fin.castLE hℓ i)) =
      uniformOfFintype (Request N → Bits ℓ) := by
  let e : Request N × Fin ℓ ↪ Bits N × Fin N :=
    pad.prodMap ⟨Fin.castLE hℓ, Fin.castLE_injective hℓ⟩
  rw [← uniformOfFintype_map_equiv (Equiv.curry (Bits N) (Fin N) Bool),
    ← uniformOfFintype_map_equiv (Equiv.curry (Request N) (Fin ℓ) Bool),
    ← uniform_map_restrict e (A := Bool), PMF.map_comp, PMF.map_comp]
  rfl

private theorem coins_advantage_eq {N ℓ : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (F : Bits N → Bits N → Bits N) (hℓ : ℓ ≤ N) (pad : Request N ↪ Bits N)
    (D : S → OracleComp (Request N) (Bits ℓ) Bool) :
    advantage
      ((uniformOfFintype (Bits N × S)).map fun ks =>
        (D ks.2).run fun w i => F ks.1 (pad w) (Fin.castLE hℓ i))
      ((uniformOfFintype S).bind fun s => (LazySampling.lazyRF (D s) .empty).map Prod.fst) =
    prfAdvantage F (fun s => Framework.OracleComp.reindex pad
      (fun _ y i => y (Fin.castLE hℓ i)) (D s)) := by
  let : Fintype (Request N) := Fintype.ofInjective pad pad.injective
  unfold prfAdvantage advantage winProb prfReal prfRand
  simp only [Framework.OracleComp.run_reindex, LazySampling.lazyRF_map_fst]
  suffices h : (uniformOfFintype S).bind (fun s =>
      (uniformOfFintype (Request N → Bits ℓ)).map fun f => (D s).run f) =
      (uniformOfFintype ((Bits N → Bits N) × S)).map (fun fs =>
        (D fs.2).run fun w i => fs.1 (pad w) (Fin.castLE hℓ i)) by rw [h]
  rw [← uniformOfFintype_map_equiv (Equiv.prodComm S (Bits N → Bits N)), PMF.map_comp,
    uniformOfFintype_map_prod]
  congr 1
  funext s
  rw [← uniform_map_padded_prefix hℓ pad, PMF.map_comp]
  rfl

/-- **Pseudorandom coins derived from a pseudorandom function.** For each security parameter $n$,
let $F_n$ have $N(n)$-bit keys, inputs and outputs, and let $\ell(n) \le N(n)$. Let `pad` inject
request words of length strictly less than $N(n)$ into $N(n)$ bits (different padded words
cannot be proper prefixes because they all have the same length). In the real game, a uniform
key $k$ and uniform experiment coins $s$ from a finite nonempty set $S_n$ are drawn independently.
Each request $w$ is answered statelessly by the first $\ell(n)$ bits of $F_n(k, \mathrm{pad}(w))$.
In the ideal game, the experiment uses the same uniform coin law, and a lazy random function
from the empty table supplies an independent uniform $\ell(n)$-bit answer on each fresh request
and reuses the recorded answer on every repeat. This includes $\ell(n)=0$ (the unique empty
answer) and $N(n)=0$ (no requests).

For every adaptive Boolean-output experiment and each $n$, the absolute difference of its
acceptance probabilities in the two games equals the PRF advantage of its simulation: use the
same experiment coins, send one padded query per request, and truncate the returned answer
before invoking the experiment's continuation. If $F$ is PRF-secure against `Admissible`, then
every experiment family whose simulation is in `Admissible` has negligible advantage. No
running-time model is imposed; the caller supplies the admissibility of the padded simulation.

This is the adaptive padded variant of the PRF replacement argument in Dan Boneh and Victor Shoup,
*A Graduate Course in Applied Cryptography*, version 0.6, Sections 4.4.1–4.4.2 and 4.4.4
(Theorem 4.8 is the fixed-query analogue). See also Oded Goldreich, *Two Remarks Concerning the
Goldwasser-Micali-Rivest Signature Scheme*, Section 3, p. 107, for the stateless application. -/
theorem pseudorandom_coins_from_prf {N ℓ : ℕ → ℕ} {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (F : (n : ℕ) → Bits (N n) → Bits (N n) → Bits (N n))
    (hℓ : ∀ n, ℓ n ≤ N n) (pad : (n : ℕ) → Request (N n) ↪ Bits (N n))
    (Admissible : ((n : ℕ) → S n → OracleComp (Bits (N n)) (Bits (N n)) Bool) → Prop) :
    let simulate := fun n (D : S n → OracleComp (Request (N n)) (Bits (ℓ n)) Bool) s =>
      Framework.OracleComp.reindex (pad n) (fun _ y i => y (Fin.castLE (hℓ n) i)) (D s)
    let real := fun n (D : S n → OracleComp (Request (N n)) (Bits (ℓ n)) Bool) =>
      (uniformOfFintype (Bits (N n) × S n)).map fun ks =>
        (D ks.2).run fun w i => F n ks.1 (pad n w) (Fin.castLE (hℓ n) i)
    let ideal := fun n (D : S n → OracleComp (Request (N n)) (Bits (ℓ n)) Bool) =>
      (uniformOfFintype (S n)).bind fun s => (LazySampling.lazyRF (D s) .empty).map Prod.fst
    (∀ n D, advantage (real n D) (ideal n D) = prfAdvantage (F n) (simulate n D)) ∧
      (PRFSecure F Admissible → AsymptoticallySecure (fun n D => advantage (real n D) (ideal n D))
        (fun D => Admissible fun n => simulate n (D n))) := by
  dsimp only
  refine ⟨fun n D => coins_advantage_eq (F n) (hℓ n) (pad n) D, ?_⟩
  intro hF D hD
  have h := hF (fun n s => Framework.OracleComp.reindex (pad n)
    (fun _ y i => y (Fin.castLE (hℓ n) i)) (D n s)) hD
  convert h using 1
  funext n
  exact coins_advantage_eq (F n) (hℓ n) (pad n) (D n)

end Cslib.Crypto.PRF
