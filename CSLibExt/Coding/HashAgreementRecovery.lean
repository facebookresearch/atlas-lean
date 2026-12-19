/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.BoundedUniversalHashing
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Recovering a finite word by maximum hash agreement

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §20.4, Theorem 20.4.1 and Algorithms 20.4.2–20.4.3, pp. 399–401.
-/

@[expose] public section

namespace Cslib.CodingTheory.HashAgreementRecovery

open Cslib.Crypto.BoundedUniversalHashing Finset

variable {Key Input Output State : Type*} [Fintype Key]

open scoped Classical in
/-- **Uniform challenge acceptance.** Given a keyed hash $H$, a deterministic answer function
$A$, a state $s$ and a candidate input $x$, this is the fraction of keys $j$ with
$A(s,j)=H(j,x)$. On nonempty finite key sets it is the acceptance probability for a uniform
challenge. The real quotient is zero by convention for an empty key set.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §20.4, Theorem 20.4.1, pp. 399–401 (finite agreement probability).
-/
noncomputable def acceptance (H : Key → Input → Output) (A : State → Key → Output)
    (s : State) (x : Input) : ℝ :=
  ((univ.filter fun j ↦ A s j = H j x).card : ℝ) / Fintype.card Key

/-- **Maximum-agreement reconstruction.** Fix a hash family $H$ on a finite key set and a
deterministic answer function $A$ of the stored state and the key. For each state $s$, choose
an input from the nonempty finite input space maximizing its fraction of agreements with
$A(s,\cdot)$ over the keys. A fixed choice resolves ties; the original input is not needed by
the reconstruction rule.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §20.4, Theorem 20.4.1, pp. 399–401 (finite reconstruction rule).
-/
noncomputable def reconstruct [Finite Input] [Nonempty Input] (H : Key → Input → Output)
    (A : State → Key → Output) (s : State) : Input := by
  letI := Fintype.ofFinite Input
  exact (univ.exists_max_image (acceptance H A s) univ_nonempty).choose

private theorem acceptance_le_max [Finite Input] [Nonempty Input] (H : Key → Input → Output)
    (A : State → Key → Output) (s : State) (x : Input) :
    acceptance H A s x ≤ acceptance H A s (reconstruct H A s) := by
  let _ := Fintype.ofFinite Input
  exact (univ.exists_max_image (acceptance H A s) univ_nonempty).choose_spec.2 x (mem_univ _)

private theorem sum_acceptance_le [Nonempty Key] (H : Key → Input → Output)
    (A : State → Key → Output) (s : State) (x y : Input) :
    acceptance H A s x + acceptance H A s y ≤ 1 + collisionProbability H x y := by
  classical
  let S (z : Input) := univ.filter fun j ↦ A s j = H j z
  let C := univ.filter fun j ↦ H j x = H j y
  have hsub : S x ∩ S y ⊆ C := by
    intro j hj
    obtain ⟨hx, hy⟩ := mem_inter.mp hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2⟩
  have hcount : (S x).card + (S y).card ≤ Fintype.card Key + C.card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add (card_le_univ _) (card_le_card hsub)
  have hK : (0 : ℝ) < Fintype.card Key := Nat.cast_pos.mpr Fintype.card_pos
  change (S x).card / (Fintype.card Key : ℝ) + (S y).card / Fintype.card Key ≤
    1 + C.card / (Fintype.card Key : ℝ)
  rw [← add_div]
  calc _ ≤ ((Fintype.card Key : ℝ) + C.card) / Fintype.card Key :=
         div_le_div_of_nonneg_right (by exact_mod_cast hcount) hK.le
       _ = _ := by rw [add_div, div_self hK.ne']

/-- **Strict agreement implies exact recovery.** Let the keys and inputs be finite nonempty
sets. Suppose $\varepsilon\ge0$ and the hash outputs of any two distinct inputs agree on at
most an $\varepsilon$ fraction of keys. Fix a state $s$ and a deterministic response function.
If the responses from $s$ agree with the hashes of input $x$ on a fraction strictly larger
than $(1+\varepsilon)/2$, maximum-agreement reconstruction from $s$ returns $x$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §20.4, Theorem 20.4.1, pp. 399–401 (finite information recovery).
-/
theorem reconstruct_eq_of_lt_acceptance [Finite Input] [Nonempty Input]
    {H : Key → Input → Output} {ε : ℝ} (hH : IsBoundedUniversal H ε)
    (A : State → Key → Output) (s : State) (x : Input) (hx : (1 + ε) / 2 < acceptance H A s x) :
    reconstruct H A s = x := by
  have : Nonempty Key := hH.1
  by_contra hne
  have h := sum_acceptance_le H A s (reconstruct H A s) x
  linarith [acceptance_le_max H A s x, hH.2.2 _ _ hne]

/-- **Distinct successful inputs need distinct states.** Fix finite nonempty input and key
sets and $\varepsilon\ge0$. Assume different inputs have equal hashes on at most an
$\varepsilon$ fraction of keys. For deterministic storage and response functions, call an
input successful when its stored state gives the correct hash on more than a
$(1+\varepsilon)/2$ fraction of keys. Storage restricted to the successful inputs is
injective.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §20.4, Theorem 20.4.1 and Algorithm 20.4.3, pp. 400–401, recover an
input above strict agreement $(1+\varepsilon)/2$ by minimum-distance decoding. Injectivity of
deterministic storage on the successful inputs is deduced here, not a bit-length bound. -/
theorem store_injOn_success [Finite Input] [Nonempty Input] {H : Key → Input → Output} {ε : ℝ}
    (hH : IsBoundedUniversal H ε) (A : State → Key → Output) (store : Input → State) :
    Set.InjOn store {x | (1 + ε) / 2 < acceptance H A (store x) x} := by
  intro x hx y hy hxy
  exact (reconstruct_eq_of_lt_acceptance hH A _ x hx).symm.trans
    ((congrArg (reconstruct H A) hxy).trans (reconstruct_eq_of_lt_acceptance hH A _ y hy))

end Cslib.CodingTheory.HashAgreementRecovery
