/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership.Loops
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Perm

/-!
# Counting accepted certificates

The certificates of length `L ≥ n²` accepted for a matrix with entry bits `E` are in bijection with
the permutations `σ` of `n` columns whose entries `(i, σ i)` are all `1` (`ncard_target`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership

open MetaMathlibExt BitstringEncoding

-- Padded permutation matrix as a function. For a permutation $\sigma$ of $\{0, \dots, n - 1\}$
-- and a length $L$, the function on $\{0, \dots, L - 1\}$ whose value at $k$ is the $k$-th bit of
-- the permutation matrix of $\sigma$ followed by $L - n^2$ bits `false` (`false` past the end).
def certFun {n : ℕ} (L : ℕ) (σ : Equiv.Perm (Fin n)) : Fin L → Bool :=
  fun k => (cert σ ++ List.replicate (L - n * n) false).getD k false

theorem ofFn_certFun {n : ℕ} (L : ℕ) (hL : n * n ≤ L) (σ : Equiv.Perm (Fin n)) :
    List.ofFn (certFun L σ) = cert σ ++ List.replicate (L - n * n) false := by
  apply List.ext_getElem (by simp [length_cert]; omega)
  intro i h1 h2
  simp [certFun, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **Counting accepted certificates.** If $E$ has $n^2$ bits and $n^2 \le L$, the number of
functions $w : \{0, \dots, L - 1\} \to \{\mathrm{true}, \mathrm{false}\}$ whose bit string
$w_0 \dots w_{L-1}$ is an accepted certificate for the dimension $n$ and the entry bits $E$ is
the number of permutations $\sigma$ of $\{0, \dots, n - 1\}$ with $E_{i n + \sigma(i)}$ true for
every $i < n$ (positions of $E$ counted from $0$). -/
theorem ncard_target (n : ℕ) (E : List Bool) (L : ℕ) (hE : E.length = n * n) (hL : n * n ≤ L) :
    Set.ncard {w : Fin L → Bool | Target n E (List.ofFn w)} =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        ∀ i : Fin n, E[i.val * n + (σ i).val]? = some true).card := by
  have hinj : Function.Injective (certFun (n := n) L) := by
    intro σ τ h
    have := congrArg List.ofFn h
    rw [ofFn_certFun L hL, ofFn_certFun L hL] at this
    exact cert_inj (List.append_inj this (by simp [length_cert])).1
  set G : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    ∀ i : Fin n, E[i.val * n + (σ i).val]? = some true with hG
  have hset : {w : Fin L → Bool | Target n E (List.ofFn w)} =
      certFun (n := n) L '' (G : Set (Equiv.Perm (Fin n))) := by
    ext w
    simp only [Set.mem_ofPred_eq, Target, hE, true_and, List.length_ofFn, hG, Finset.coe_filter,
      Finset.mem_univ, Set.mem_image]
    constructor
    · rintro ⟨σ, hσ, hw⟩
      refine ⟨σ, hσ, ?_⟩
      apply List.ofFn_injective
      rw [ofFn_certFun L hL, hw]
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ, hσ, ofFn_certFun L hL σ⟩
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership
