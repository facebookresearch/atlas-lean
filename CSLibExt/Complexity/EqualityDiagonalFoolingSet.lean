/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.FoolingSet
public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi

/-!
# Diagonal fooling set for equality

For every `n`, the diagonal `S_n = {(x, x) : x ∈ {0,1}^n}`, as
`(Finset.univ : Finset (Fin n → Bool)).diag`, is a fooling set with value `true` and of size
`2 ^ n` for the equality function `eqFn n`, so every list of monochromatic-`1` rectangles
covering the inputs where `eqFn n` is `true` has at least `2 ^ n` entries.

## Main results

* `Cslib.Complexity.FoolingSet.eq_diagonal_fooling_set`: the three clauses above.

The fooling-set interface is `Protocol.IsFoolingSet`; the rectangle-cover clause follows
from the counting step `Cslib.Complexity.FoolingSet.fooling_card_le`, since the diagonal
lies in the `1`-fiber.

## References

* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press,
  1997, Section 1.3.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
  University Press, 2009, Section 13.2.1 (read as the authors' online version of 8 January
  2007, §12.2.1).
-/

@[expose] public section

namespace Cslib.Complexity.FoolingSet

open MathlibExt.Computability.CommunicationComplexity

/-- **Diagonal fooling set for equality.** For every $n \ge 0$, the diagonal
$S_n = \{(x, x) : x \in \{0,1\}^n\}$ is a $1$-fooling set of size $2^n$ for the equality
function $\mathrm{EQ}_n$, so every cover of $\mathrm{EQ}_n^{-1}(1)$ by a list of
monochromatic-$1$ rectangles has at least $2^n$ entries.

Sources: E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University
Press, 1997, Section 1.3, https://doi.org/10.1017/CBO9780511574948; S. Arora and B. Barak,
*Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Section
13.2.1, https://doi.org/10.1017/CBO9780511804090 (read as the authors' online version of 8
January 2007, §12.2.1). Arora and Barak use the diagonal pairs to bound deterministic
communication for equality. The list-cover statement, including the zero-bit case, is proved
here. -/
theorem eq_diagonal_fooling_set (n : ℕ) :
    Protocol.IsFoolingSet (eqFn n) (Finset.univ : Finset (Fin n → Bool)).diag true ∧
    ((Finset.univ : Finset (Fin n → Bool)).diag).card = 2 ^ n ∧
    ∀ rects : List (Finset (Fin n → Bool) × Finset (Fin n → Bool)),
      (∀ r ∈ rects, RectMono (fun p => eqFn n p.1 p.2) r.1 r.2) →
      (∀ x y, eqFn n x y = true → ∃ r ∈ rects, x ∈ r.1 ∧ y ∈ r.2) →
      2 ^ n ≤ rects.length := by
  set S := (Finset.univ : Finset (Fin n → Bool)).diag
  have hdiag : ∀ s ∈ S, s.1 = s.2 := fun s hs => (Finset.mem_diag.1 hs).2
  have htrue : ∀ s ∈ S, eqFn n s.1 s.2 = true := fun s hs => by simp [eqFn, hdiag s hs]
  have hcross : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → eqFn n s.1 t.2 = false := by
    intro s hs t ht hst
    have hne : s.1 ≠ t.2 := fun h =>
      hst (Prod.ext (h.trans (hdiag t ht).symm) ((hdiag s hs).symm.trans h))
    simp [eqFn, hne]
  have hcard : S.card = 2 ^ n := by
    simp [S, Finset.diag_card]
  refine ⟨⟨htrue, fun s hs t ht hst => Or.inl (by simp [hcross s hs t ht hst])⟩, hcard, ?_⟩
  intro rects hmono hcover
  have hfool : IsFooling (fun p => eqFn n p.1 p.2) S :=
    ⟨htrue, fun s hs t ht hst => Or.inl (hcross s hs t ht hst)⟩
  rw [← hcard]
  exact fooling_card_le _ S hfool rects hmono fun p hp => hcover p.1 p.2 (htrue p hp)

end Cslib.Complexity.FoolingSet
