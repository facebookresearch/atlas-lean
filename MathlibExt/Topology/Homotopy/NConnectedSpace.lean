/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Connectivity through a homotopy degree

The degree-zero condition is about path components rather than connected components. Requiring a
nonempty space separately prevents the conditions at every basepoint from holding vacuously.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1, p. 346.
  Page numbers here are those of that edition.
-/

@[expose] public section

namespace Topology

/-- **An $n$-connected space.** For $n\ge 0$, a topological space $X$ is $n$-connected if it is
nonempty and $\pi_i(X,x)$ is trivial for every $x\in X$ and $0\le i\le n$. In degree zero,
triviality means that there is just one path component; in positive degrees it means that the
homotopy group has just its identity element.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 346. -/
def IsNConnectedSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ (x : X) (i : ℕ), i ≤ n → Subsingleton (π_ i X x)

namespace IsNConnectedSpace

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

theorem of_le (h : IsNConnectedSpace n X) (hm : m ≤ n) : IsNConnectedSpace m X :=
  ⟨h.1, fun x i hi ↦ h.2 x i (hi.trans hm)⟩

theorem succ_iff : IsNConnectedSpace (n + 1) X ↔
    IsNConnectedSpace n X ∧ ∀ x : X, Subsingleton (π_ (n + 1) X x) := by
  constructor
  · exact fun h ↦ ⟨h.of_le (Nat.le_succ n), fun x ↦ h.2 x _ le_rfl⟩
  · rintro ⟨hn, hs⟩
    refine ⟨hn.1, fun x i hi ↦ ?_⟩
    rcases hi.lt_or_eq with h | rfl
    · exact hn.2 x i (Nat.le_of_lt_succ h)
    · exact hs x

/-- **Zero-connectivity is path-connectedness.** A space is $0$-connected exactly when it is
nonempty and any two of its points can be joined by a path.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 346. -/
theorem zero_iff : IsNConnectedSpace 0 X ↔ PathConnectedSpace X := by
  constructor
  · rintro ⟨⟨x⟩, h⟩
    exact pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨ZerothHomotopy.mk x⟩,
      HomotopyGroup.pi0EquivZerothHomotopy.subsingleton_congr.mp (h x 0 le_rfl)⟩
  · intro h
    refine ⟨h.nonempty, fun x i hi ↦ ?_⟩
    obtain rfl := Nat.le_zero.mp hi
    exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton_congr.mpr inferInstance

/-- **One-connectivity is simple connectivity.** A topological space is $1$-connected exactly
when it is simply connected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 346. -/
theorem one_iff : IsNConnectedSpace 1 X ↔ SimplyConnectedSpace X := by
  rw [succ_iff, zero_iff]
  constructor
  · rintro ⟨hpc, hπ⟩
    refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hpc, fun x p ↦ ?_⟩
    have hs := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.mp (hπ x)
    exact Quotient.exact (congrArg FundamentalGroup.toPath
      (hs.elim (FundamentalGroup.fromPath ⟦p⟧) (FundamentalGroup.fromPath ⟦Path.refl x⟧)))
  · intro h
    exact ⟨inferInstance, fun _ ↦
      HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.mpr inferInstance⟩

end IsNConnectedSpace
end Topology
