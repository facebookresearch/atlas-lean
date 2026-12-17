/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Order.Atoms

/-!
# Minimal ring extensions

An inclusion of commutative rings `R ⊂ S` is a minimal ring extension when it is proper and no ring
lies strictly between `R` and `S`. Inside `S` this says that the subring `R` is a coatom of the
lattice of subrings of `S`: a maximal proper subring.

## Main definitions

* `Subring.IsMinimalRingExtension`: a subring `R` of a commutative ring `S` such that `R ⊂ S` is
  a minimal ring extension.

## Main statements

* `Subring.isMinimalRingExtension_iff`: `R ≠ ⊤`, and every subring containing `R` is `R` or `⊤`.

## References

* M. Ben Nasr and N. Jarboui, *A simple proof of the Ferrand–Olivier classification of the
  minimal ring extensions of a field*, Palestine Journal of Mathematics 11(4) (2022), 31–32, §1,
  p. 31.
* R. Kumar and A. Gaur, *On minimal ring extensions*, arXiv:2005.07217v1, §1, pp. 1–2.
-/

@[expose] public section

namespace Subring

variable {S : Type*} [CommRing S]

/-- **Minimal extension of commutative rings.** Let $S$ be a commutative ring and $R$ a subring of
$S$; as every subring here, $R$ contains the identity of $S$, so $R$ and $S$ have the same
identity. The inclusion $R \subseteq S$ is a minimal ring extension when $R \ne S$ and the only
subrings $T$ of $S$ with $R \subseteq T$ are $R$ and $S$; equivalently, $R$ is a maximal proper
subring of $S$. The zero ring has no proper subring, so it is no minimal extension of any of its
subrings.

Source: M. Ben Nasr and N. Jarboui, *A simple proof of the Ferrand–Olivier classification of the
minimal ring extensions of a field*, Palestine Journal of Mathematics 11(4) (2022), 31–32, §1,
p. 31, the definition before Theorem 1; R. Kumar and A. Gaur, *On minimal ring extensions*,
arXiv:2005.07217v1, §1, pp. 1–2. -/
def IsMinimalRingExtension (R : Subring S) : Prop :=
  IsCoatom R

-- The definition spelled out: `R` is proper, and every subring containing `R` is `R` or `⊤`.
theorem isMinimalRingExtension_iff {R : Subring S} :
    R.IsMinimalRingExtension ↔ R ≠ ⊤ ∧ ∀ T : Subring S, R ≤ T → T = R ∨ T = ⊤ := by
  refine ⟨fun h => ⟨h.1, fun T hRT => ?_⟩, fun h => ⟨h.1, fun T hRT => ?_⟩⟩
  · rcases eq_or_lt_of_le hRT with hRT | hRT
    · exact Or.inl hRT.symm
    · exact Or.inr (h.2 T hRT)
  · exact (h.2 T hRT.le).resolve_left (ne_of_gt hRT)

-- A minimal ring extension is proper.
theorem IsMinimalRingExtension.ne_top {R : Subring S} (h : R.IsMinimalRingExtension) : R ≠ ⊤ :=
  h.1

end Subring
