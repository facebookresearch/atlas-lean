/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib

/-!
# Wanted: flow utility in the summary statistic is increasing and single-crossing

One period (with one-dimensional decisions) of Lemma 2 of Eső and Szentes,
"Dynamic contracting: an irrelevance theorem": rewriting the flow utility in terms
of the summary statistic that the contractible signal depends on yields a utility
that is strictly increasing in the type and single-crossing in type–statistic and
in type–decision.
-/

@[expose] public section

namespace WantedExt.Economics.FlowUtilitySingleCrossingWanted

/-- The summary-statistic domain `D`: pairs `(θ, y)` with `θ ∈ Θ` and
`y = f (θ, a)` for some `a ∈ A`. -/
def summarySet (f : ℝ → ℝ → ℝ) (Θ A : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Θ ∧ ∃ a ∈ A, f p.1 a = p.2}

open Classical in
/-- The hidden action `a (θ, y)` with `f (θ, a (θ, y)) = y`, chosen when such an
action exists. On `D` this is the page's action (unique since `f_a > 0` makes
`f (θ, ·)` injective); off `D` the value is the arbitrary default `0`. -/
noncomputable def summaryAction (f : ℝ → ℝ → ℝ) (A : Set ℝ) (θ y : ℝ) : ℝ :=
  if h : ∃ a ∈ A, f θ a = y then Classical.choose h else 0

/-- The flow utility in terms of the summary statistic:
`w (θ, y, x) = u (θ, a (θ, y), x)`. -/
noncomputable def flowUtility (u : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (A : Set ℝ) (θ y x : ℝ) : ℝ :=
  u θ (summaryAction f A θ y) x

/-- **Flow utility in terms of the summary statistic is increasing and
single-crossing** (one period of Lemma 2 of Eső–Szentes with one-dimensional
decisions). Let `Θ`, `A` and `X` be open intervals (possibly unbounded, encoded
as nonempty open `OrdConnected` sets of reals), `f` a twice continuously
differentiable summary statistic on `Θ × A` and `u` a twice continuously
differentiable flow utility on `Θ × A × X`. Subscripts denote partial derivatives
taken with `deriv` (a derivative that does not exist is `0` by convention); mixed
partials differentiate in subscript order, e.g. `u_{θa} = ∂/∂a (∂u/∂θ)`. Suppose
that on their domains `f_a > 0` and `f_θ > 0`; `u_θ > 0` and `u_a < 0`;
`u_{aa} ≤ 0` and `u_{θa} ≥ 0`; `f_{aa} f_θ ≤ f_a f_{aθ}`; and
`u_{θx} f_a ≥ u_{ax} f_θ`. With `D` the `summarySet`, `a` the `summaryAction`
and `w` the `flowUtility`, `D` is open, `a` is twice continuously differentiable
on `D`, `a` inverts `f` on `D`, and on `D × X` the utility `w` is strictly
increasing in `θ` (`w_θ > 0`) and satisfies `w_{θy} ≥ 0` (single crossing in type
and summary statistic) and `w_{θx} ≥ 0` (single crossing in type and decision).

Source: P. Eső and B. Szentes, "Dynamic contracting: an irrelevance theorem",
_Theoretical Economics_ 12(1) (2017), 109–139, https://doi.org/10.3982/te2127:
Section 4.2, the definition of `w_t` and Lemma 2 (p. 125), with Assumption
2(ii)–(iii) (p. 122), Assumption 3(i)–(ii) (p. 123) and Assumption 5 (p. 124);
proof of Lemma 2 in Appendix A (pp. 135–136). This states one period of the lemma
with one-dimensional decisions, the case the source's proof treats, and assumes
twice continuous differentiability, which the proof uses; the source's assumptions
require only continuous differentiability. -/
public theorem_wanted flow_utility_single_crossing
    {Θ A X : Set ℝ}
    (hΘopen : IsOpen Θ) (hΘconn : Θ.OrdConnected) (hΘne : Θ.Nonempty)
    (hAopen : IsOpen A) (hAconn : A.OrdConnected) (hAne : A.Nonempty)
    (hXopen : IsOpen X) (hXconn : X.OrdConnected) (hXne : X.Nonempty)
    (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2) (Θ ×ˢ A))
    (hu : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2)
      (Θ ×ˢ (A ×ˢ X)))
    (h1 : ∀ θ ∈ Θ, ∀ a ∈ A,
      0 < deriv (f θ) a ∧ 0 < deriv (fun θ' => f θ' a) θ)
    (h2 : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      0 < deriv (fun θ' => u θ' a x) θ ∧ deriv (fun a' => u θ a' x) a < 0)
    (h3 : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun a' => deriv (fun a'' => u θ a'' x) a') a ≤ 0 ∧
      0 ≤ deriv (fun a' => deriv (fun θ' => u θ' a' x) θ) a)
    (h4 : ∀ θ ∈ Θ, ∀ a ∈ A,
      deriv (fun a' => deriv (f θ) a') a * deriv (fun θ' => f θ' a) θ ≤
      deriv (f θ) a * deriv (fun θ' => deriv (f θ') a) θ)
    (h5 : ∀ θ ∈ Θ, ∀ a ∈ A, ∀ x ∈ X,
      deriv (fun x' => deriv (fun a' => u θ a' x') a) x *
        deriv (fun θ' => f θ' a) θ ≤
      deriv (fun x' => deriv (fun θ' => u θ' a x') θ) x * deriv (f θ) a) :
    IsOpen (summarySet f Θ A) ∧
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => summaryAction f A p.1 p.2)
      (summarySet f Θ A) ∧
    (∀ θ y, (θ, y) ∈ summarySet f Θ A →
      summaryAction f A θ y ∈ A ∧
      f θ (summaryAction f A θ y) = y) ∧
    ∀ θ y, (θ, y) ∈ summarySet f Θ A → ∀ x ∈ X,
      0 < deriv (fun θ' => flowUtility u f A θ' y x) θ ∧
      0 ≤ deriv (fun y' =>
        deriv (fun θ' => flowUtility u f A θ' y' x) θ) y ∧
      0 ≤ deriv (fun x' =>
        deriv (fun θ' => flowUtility u f A θ' y x') θ) x

end WantedExt.Economics.FlowUtilitySingleCrossingWanted
