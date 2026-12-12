/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.InteractiveProofs.Padding
import CSLibExt.Complexity.InteractiveProofs.PaddingPolyTime
import CSLibExt.Computability.Complexity.PolynomialEncoding.Combinators
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst

/-!
# Closure under reductions and a relaxed membership criterion for IP

* `mem_IP_of_unary`: a verifier whose numbers of rounds and coins and whose message-length cap
  depend on the input, each computable in unary in polynomial time, gives membership in
  `Cslib.Complexity.Classes.IP`. The padded verifier of
  `CSLibExt.Complexity.InteractiveProofs.Padding` realizes it with the fixed polynomial
  bounds that `IP` requires.
* `mem_IP_of_polyManyOneRed`: `IP` is closed under polynomial-time many-one reductions.

Sources: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009, Chapter 8; S. Goldwasser, S. Micali and C. Rackoff, "The knowledge
complexity of interactive proof systems", SIAM J. Comput. 18 (1989), 186-208.
-/

@[expose] public section

namespace Cslib.Complexity.InteractiveProofs

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

/-- **Membership in IP with per-input rounds, coins and cap.** Let $V_{\mathrm{msg}}$ and
$V_{\mathrm{dec}}$ be polynomial-time verifier functions and let $\rho, \sigma, \kappa$ assign
to each input $x$ a number of rounds, a number of coins and a message-length cap such that
$x \mapsto 0^{\rho(x)}$, $x \mapsto 0^{\sigma(x)}$ and $x \mapsto 0^{\kappa(x)}$ are
polynomial-time. If for every input $x$ with $L(x)$ true some prover makes the game with cap
$\kappa(x)$, coins in $\{0,1\}^{\sigma(x)}$ and $\rho(x)$ rounds accept on at least $2/3$ of the
coin strings, and for every $x$ with $L(x)$ false every prover makes it accept on at most $1/3$
of them, then $L \in \mathsf{IP}$. -/
theorem mem_IP_of_unary {L : List Bool → Bool}
    (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool) (ρ σ κ : List Bool → ℕ)
    (hVmsg : IsPolyTime Vmsg) (hVdec : IsPolyTime Vdec)
    (hρ : IsPolyTime fun x => List.replicate (ρ x) false)
    (hσ : IsPolyTime fun x => List.replicate (σ x) false)
    (hκ : IsPolyTime fun x => List.replicate (κ x) false)
    (hyes : ∀ x, L x = true → ∃ P : List (List Bool) → List Bool,
      3 * Set.ncard {coins : Fin (σ x) → Bool |
        IPGame (κ x) Vmsg Vdec P x (List.ofFn coins) (ρ x) [] = true} ≥ 2 * 2 ^ (σ x))
    (hno : ∀ x, L x = false → ∀ P : List (List Bool) → List Bool,
      3 * Set.ncard {coins : Fin (σ x) → Bool |
        IPGame (κ x) Vmsg Vdec P x (List.ofFn coins) (ρ x) [] = true} ≤ 2 ^ (σ x)) :
    L ∈ IP := by
  obtain ⟨r, hr⟩ := IsPolyTime.length_bound hρ
  obtain ⟨s, hs⟩ := IsPolyTime.length_bound hσ
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hκ
  exact mem_IP_of_padded Vmsg Vdec ρ σ κ s r q (fun x => by simpa using hr x)
    (fun x => by simpa using hs x) (fun x => by simpa using hq x)
    (isPolyTime_padMsg hVmsg hρ hσ) (isPolyTime_padDec hVdec hρ hσ hκ) hyes hno

/-- **IP is closed under polynomial-time many-one reductions.** If $L_1$ reduces to $L_2$ by a
polynomial-time function and $L_2 \in \mathsf{IP}$, then $L_1 \in \mathsf{IP}$. -/
theorem mem_IP_of_polyManyOneRed {L₁ L₂ : List Bool → Bool}
    (h : Cslib.Complexity.PolyManyOneRed L₁ L₂) (h₂ : L₂ ∈ IP) : L₁ ∈ IP := by
  obtain ⟨f, hf, hred⟩ := h
  obtain ⟨s, r, q, Vmsg, Vdec, hVmsg, hVdec, hL⟩ := h₂
  refine mem_IP_of_unary (fun p => Vmsg (f p.1, p.2)) (fun p => Vdec (f p.1, p.2))
    (fun x => r.eval (f x).length) (fun x => s.eval (f x).length)
    (fun x => q.eval (f x).length) (hf.map_fst_any.comp hVmsg)
    (hf.map_fst_any.comp hVdec) (hf.comp (polySize r)) (hf.comp (polySize s))
    (hf.comp (polySize q)) ?_ ?_
  · intro x hx
    rw [hred] at hx
    obtain ⟨P, hP⟩ := (hL (f x)).1 hx
    exact ⟨P, by simpa only [ipGame_comp_input] using hP⟩
  · intro x hx P
    rw [hred] at hx
    simpa only [ipGame_comp_input] using (hL (f x)).2 hx P

end Cslib.Complexity.InteractiveProofs
