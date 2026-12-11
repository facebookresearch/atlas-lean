/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RotationMapExpansion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace WantedExt.GraphTheory.SmallBiasCayleyExpander

open MathlibExt.Combinatorics

private def chi {ℓ : ℕ} (a x : Fin ℓ → ZMod 2) : ℝ :=
  (-1 : ℝ) ^ (dotProduct a x).val

private noncomputable def bias {ℓ d : ℕ} (s : Fin d → (Fin ℓ → ZMod 2))
    (a : Fin ℓ → ZMod 2) : ℝ :=
  (d : ℝ)⁻¹ * ∑ j, (-1 : ℝ) ^ (dotProduct a (s j)).val

private def cayley {ℓ d : ℕ} (s : Fin d → (Fin ℓ → ZMod 2)) :
    RotationMap (Fin ℓ → ZMod 2) (Fin d) where
  rot p := (p.1 + s p.2, p.2)
  rot_rot := by
    intro p
    obtain ⟨u, j⟩ := p
    have hadd : ∀ t : ZMod 2, t + t = 0 := by decide
    have h2 : s j + s j = 0 := funext fun i => hadd (s j i)
    change ((u + s j + s j, j) : (Fin ℓ → ZMod 2) × Fin d) = (u, j)
    rw [add_assoc, h2, add_zero]

private def dartCount {ℓ d : ℕ} (s : Fin d → (Fin ℓ → ZMod 2))
    (S T : Finset (Fin ℓ → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun p : (Fin ℓ → ZMod 2) × Fin d =>
    p.1 ∈ S ∧ ((cayley s).rot p).1 ∈ T).card

/-- **Cayley graphs of the Boolean cube with small-bias generators are expanders.**
Let `s : Fin d → (Fin ℓ → ZMod 2)` with `0 < d`, and let `cayley s` be the `d`-regular
multigraph on `Fin ℓ → ZMod 2` whose `j`-th edge joins `u` to `u + s j`. Suppose the
generators are `ε`-biased for some `ε ≥ 0`: `|bias s a| ≤ ε` for every nonzero `a`, where
`bias s a = (d : ℝ)⁻¹ * ∑ j, (-1 : ℝ) ^ (dotProduct a (s j)).val`. Then the normalized
walk is diagonal in the character basis with eigenvalue `bias s a` on `chi a`, the spectral
expansion is at most `ε`, and the edge count satisfies the expander mixing bound with
`λ = ε`.

Sources: R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014;
S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bulletin
of the American Mathematical Society, 2006. -/
public theorem_wanted smallBiasCayleyExpander
    {ℓ d : ℕ} (s : Fin d → (Fin ℓ → ZMod 2)) (ε : ℝ)
    (hd : 0 < d) (hε : 0 ≤ ε)
    (hbias : ∀ a : Fin ℓ → ZMod 2, a ≠ 0 → |bias s a| ≤ ε) :
    (∀ a v : Fin ℓ → ZMod 2,
      (cayley s).normalizedWalk (chi a) v = bias s a * chi a v) ∧
    (cayley s).walkLambda ≤ ε ∧
    ∀ S T : Finset (Fin ℓ → ZMod 2),
      |(dartCount s S T : ℝ) / (Fintype.card (Fin ℓ → ZMod 2) * d : ℝ) -
        (S.card : ℝ) / (Fintype.card (Fin ℓ → ZMod 2) : ℝ) *
          ((T.card : ℝ) / (Fintype.card (Fin ℓ → ZMod 2) : ℝ))| ≤
        ε * Real.sqrt
          ((S.card : ℝ) / (Fintype.card (Fin ℓ → ZMod 2) : ℝ) *
            (1 - (S.card : ℝ) / (Fintype.card (Fin ℓ → ZMod 2) : ℝ)) *
            ((T.card : ℝ) / (Fintype.card (Fin ℓ → ZMod 2) : ℝ) *
              (1 - (T.card : ℝ) / (Fintype.card (Fin ℓ → ZMod 2) : ℝ))))

end WantedExt.GraphTheory.SmallBiasCayleyExpander
