/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureDegree

/-!
# Reindexing exact failure degrees of arrow diagrams

Let \(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) a morphism
property. Reindexing by \(\rho\) pulls back the failure support. Bounds transport
when the image of a tail lies in the corresponding original tail; they agree
when every index in that original tail is visited. Matching the boundary indices
then transports the actual last failure as well.

A shift by \(k\) identifies exact degree \(d\) with original degree \(d+k\).
A tail starting after a uniform bound has empty failure support and no exact
degree. These statements require only categories and a morphism property.

Source: derived here.
-/

@[expose] public noncomputable section

universe uC vC uD vD

namespace CategoryTheory.FunctorFamily.ArrowFailure

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]

/-- **Transporting a bound through a reindexing.** Let
\(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams, \(P\) a morphism
property, and \(\rho:\mathbb N\to\mathbb N\). If \(n>d\) implies \(\rho(n)>e\),
a uniform original bound at \(e\) gives a reindexed bound at \(d\).

Source: derived here. -/
theorem holdsAbove_reindex_of_bound (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (ρ : ℕ → ℕ) (d e : ℕ)
    (hρ : ∀ n : ℕ, d < n → e < ρ n) (h : HoldsAbove P Φ e) :
    HoldsAbove P (fun n => Φ (ρ n)) d := by
  intro n hn X
  exact h (ρ n) (hρ n hn) X

/-- **Equivalent bounds for corresponding tails.** Let \(P\) be a morphism
property and \(\Phi_n\) arrow diagrams. Suppose \(\rho\) sends indices above
\(d\) into those above \(e\), and every \(m>e\) equals \(\rho(n)\) for some
\(n>d\). The original and reindexed uniform bounds are then equivalent.

Source: derived here. -/
theorem holdsAbove_reindex_iff_of_cofinal_tail (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (ρ : ℕ → ℕ) (d e : ℕ)
    (hforward : ∀ n : ℕ, d < n → e < ρ n)
    (hbackward : ∀ m : ℕ, e < m → ∃ n : ℕ, d < n ∧ ρ n = m) :
    HoldsAbove P (fun n => Φ (ρ n)) d ↔ HoldsAbove P Φ e := by
  constructor
  · intro h m hm X
    obtain ⟨n, hn, rfl⟩ := hbackward m hm
    exact h n hn X
  · exact holdsAbove_reindex_of_bound P Φ ρ d e hforward

/-- **Exact degrees for corresponding tails and boundaries.** Let \(\Phi_n\)
be arrow diagrams and \(P\) a morphism property. Suppose \(n>d\) implies
\(\rho(n)>e\), every \(m>e\) equals \(\rho(n)\) for some \(n>d\), and
\(\rho(d)=e\). Exact failure degree \(d\) for the reindexed family is then
equivalent to exact failure degree \(e\) for the original family.

Source: derived here. -/
theorem hasDimension_reindex_iff_of_cofinal_tail (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (ρ : ℕ → ℕ) (d e : ℕ)
    (hforward : ∀ n : ℕ, d < n → e < ρ n)
    (hbackward : ∀ m : ℕ, e < m → ∃ n : ℕ, d < n ∧ ρ n = m)
    (hboundary : ρ d = e) :
    HasDimension P (fun n => Φ (ρ n)) d ↔ HasDimension P Φ e := by
  constructor
  · rintro ⟨h, hmem⟩
    refine ⟨(holdsAbove_reindex_iff_of_cofinal_tail
      P Φ ρ d e hforward hbackward).mp h, ?_⟩
    change ∃ X : C, ¬ P ((Φ e).obj X).hom
    change ∃ X : C, ¬ P ((Φ (ρ d)).obj X).hom at hmem
    simpa only [hboundary] using hmem
  · rintro ⟨h, hmem⟩
    refine ⟨(holdsAbove_reindex_iff_of_cofinal_tail
      P Φ ρ d e hforward hbackward).mpr h, ?_⟩
    change ∃ X : C, ¬ P ((Φ (ρ d)).obj X).hom
    change ∃ X : C, ¬ P ((Φ e).obj X).hom at hmem
    simpa only [hboundary] using hmem

/-- **Successor shifts of bounds.** For arrow diagrams
\(\Phi_n:C\to\operatorname{Arr}(D)\) and a morphism property \(P\), all maps
of \(\Phi_{n+1}\) beyond \(d\) have \(P\) exactly when all original maps beyond
\(d+1\) have \(P\). The diagram maps are retained by the shift.

Source: derived here. -/
theorem holdsAbove_succ_iff (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) :
    HoldsAbove P (fun n => Φ (n + 1)) d ↔ HoldsAbove P Φ (d + 1) := by
  refine holdsAbove_reindex_iff_of_cofinal_tail
    P Φ (fun n => n + 1) d (d + 1) ?_ ?_
  · intro n hn
    exact Nat.succ_lt_succ hn
  · intro m hm
    cases m with
    | zero => exact False.elim ((Nat.not_lt_zero (d + 1)) hm)
    | succ m => exact ⟨m, Nat.lt_of_succ_lt_succ hm, rfl⟩

/-- **Successor shifts of exact degrees.** For arrow diagrams and property
\(P\), exact failure degree \(d\) for \(\Phi_{n+1}\) is equivalent to exact
failure degree \(d+1\) for \(\Phi_n\). The same object supplies the boundary witness.

Source: derived here. -/
theorem hasDimension_succ_iff (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) :
    HasDimension P (fun n => Φ (n + 1)) d ↔ HasDimension P Φ (d + 1) := by
  constructor
  · rintro ⟨h, hmem⟩
    exact ⟨(holdsAbove_succ_iff P Φ d).mp h, hmem⟩
  · rintro ⟨h, hmem⟩
    exact ⟨(holdsAbove_succ_iff P Φ d).mpr h, hmem⟩

/-- **Arbitrary nonnegative shifts of bounds.** Let \(\Phi_n\) be arrow
diagrams and \(P\) a morphism property. For \(k,d\in\mathbb N\), a bound at
\(d\) for \(\Phi_{n+k}\) is equivalent to a bound at \(d+k\) for the original family.

Source: derived here. -/
theorem holdsAbove_add_iff (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (k d : ℕ) :
    HoldsAbove P (fun n => Φ (n + k)) d ↔ HoldsAbove P Φ (d + k) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    simpa only [Nat.add_succ, Nat.succ_add] using
      (holdsAbove_succ_iff P (fun n => Φ (n + k)) d).trans (ih (d + 1))

/-- **Arbitrary nonnegative shifts of exact degrees.** For arrow diagrams
\(\Phi_n\), property \(P\), and \(k,d\in\mathbb N\), the shifted family has
exact failure degree \(d\) exactly when the original family has degree \(d+k\).
Both the uniform bound and the original object witness are transported.

Source: derived here. -/
theorem hasDimension_add_iff (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (k d : ℕ) :
    HasDimension P (fun n => Φ (n + k)) d ↔ HasDimension P Φ (d + k) := by
  constructor
  · rintro ⟨h, hmem⟩
    exact ⟨(holdsAbove_add_iff P Φ k d).mp h, hmem⟩
  · rintro ⟨h, hmem⟩
    exact ⟨(holdsAbove_add_iff P Φ k d).mpr h, hmem⟩

/-- **A shifted singleton failure.** Let \(\Phi_n\) be arrow diagrams whose
\(P\)-failure support is \(\{d\}\). After shifting by \(k\), an exact failure
degree \(e\) exists exactly when \(e+k=d\). Thus only boundary degrees actually
visited by the shift can remain exact.

Source: derived here. -/
theorem hasDimension_add_iff_of_support_eq_singleton (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d k e : ℕ)
    (h : arrowFailureSupport P Φ = {d}) :
    HasDimension P (fun n => Φ (n + k)) e ↔ e + k = d :=
  (hasDimension_add_iff P Φ k e).trans
    (hasDimension_iff_of_support_eq_singleton P Φ d (e + k) h)

/-- **A tail after a uniform bound has no failures.** Let
\(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) a morphism
property with a uniform bound at \(d\). The family \(\Phi_{n+d+1}\) has empty
failure support. No nonempty-source assumption is required.

Source: derived here. -/
theorem support_add_succ_eq_empty_of_holdsAbove (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) (h : HoldsAbove P Φ d) :
    arrowFailureSupport P (fun n => Φ (n + (d + 1))) = ∅ := by
  have hindex : ∀ n : ℕ, d < n + (d + 1) := by
    intro n
    induction n with
    | zero => exact Nat.lt_succ_self d
    | succ n ih =>
      simpa only [Nat.succ_add] using lt_trans ih (Nat.lt_succ_self (n + (d + 1)))
  apply Set.ext
  intro n
  constructor
  · rintro ⟨X, hX⟩
    exact False.elim (hX (h (n + (d + 1)) (hindex n) X))
  · intro hn
    exact False.elim hn

/-- **A tail after a uniform bound has no exact failure degree.** For
\(\Phi_n:C\to\operatorname{Arr}(D)\) and property \(P\) holding on every map
beyond \(d\), the family \(\Phi_{n+d+1}\) has no exact failure degree at any
\(e\). Its support is empty, including at degree zero.

Source: derived here. -/
theorem not_hasDimension_add_succ_of_holdsAbove (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d e : ℕ) (h : HoldsAbove P Φ d) :
    ¬ HasDimension P (fun n => Φ (n + (d + 1))) e :=
  not_hasDimension_of_support_eq_empty P (fun n => Φ (n + (d + 1)))
    (support_add_succ_eq_empty_of_holdsAbove P Φ d h) e

end CategoryTheory.FunctorFamily.ArrowFailure
