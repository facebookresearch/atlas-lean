/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsRawAudit

/-!
# Local Boolean conditions for the original RF mask certificate

An oriented edge imposes one boundary condition and an agreement condition
on each other undirected edge. Nonedges never impose a condition. This
form uses the original mask decoder and ranges over the original vertices.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-- **Separate the two endpoints of an actual oriented edge.**

Source: derived here. -/
def rawMaskBoundary (t : TreeCode) (masks : List ℕ) (u v : Fin t.1.length) : Bool :=
  if (graph t).Adj u v then !audMask masks (u, v) u && audMask masks (u, v) v else true

/-- **Agree across each different undirected edge.**

Source: derived here. -/
def rawMaskAgreement (t : TreeCode) (masks : List ℕ) (u v a b : Fin t.1.length) : Bool :=
  if (graph t).Adj u v ∧ (graph t).Adj a b ∧ s(a, b) ≠ s(u, v) then
    audMask masks (u, v) a == audMask masks (u, v) b else true

/-- **The two local scans are equivalent to the original edge-side condition.**

Source: derived here. -/
theorem rawMaskChecks_iff (t : TreeCode) (masks : List ℕ) :
    ((∀ u v, rawMaskBoundary t masks u v = true) ∧
      (∀ u v a b, rawMaskAgreement t masks u v a b = true)) ↔
      ∀ e : Fin t.1.length × Fin t.1.length, (graph t).Adj e.1 e.2 →
        EdgeSide (graph t) e.1 e.2 {w | audMask masks e w = true} := by
  constructor
  · rintro ⟨hBoundary, hAgree⟩ ⟨u, v⟩ huv
    have h := hBoundary u v
    simp only [rawMaskBoundary, ite_eq_left huv, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨?_, h.2, ?_⟩
    · change audMask masks (u, v) u ≠ true
      rw [h.1]
      decide
    · intro a b hab hne
      have h' := hAgree u v a b
      simp only [rawMaskAgreement, ite_eq_left (And.intro huv (And.intro hab hne)),
        beq_iff_eq] at h'
      change audMask masks (u, v) a = true ↔ audMask masks (u, v) b = true
      rw [h']
  · intro H
    constructor
    · intro u v
      by_cases huv : (graph t).Adj u v
      · have h := H (u, v) huv
        have hu : audMask masks (u, v) u = false := by
          have h' : audMask masks (u, v) u ≠ true := h.excludes_start
          cases he : audMask masks (u, v) u with
          | false => rfl
          | true => exact (h' he).elim
        simp only [rawMaskBoundary, ite_eq_left huv, hu, Bool.not_false, Bool.true_and,
          show audMask masks (u, v) v = true from h.includes_end]
      · simp only [rawMaskBoundary, ite_eq_right huv]
    · intro u v a b
      by_cases hc : (graph t).Adj u v ∧ (graph t).Adj a b ∧ s(a, b) ≠ s(u, v)
      · have h := (H (u, v) hc.1).other_edge hc.2.1 hc.2.2
        have he : audMask masks (u, v) a = audMask masks (u, v) b := Bool.eq_iff_iff.mpr h
        simp only [rawMaskAgreement, ite_eq_left hc, beq_iff_eq, he]
      · simp only [rawMaskAgreement, ite_eq_right hc]

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
