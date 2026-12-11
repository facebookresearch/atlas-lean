/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.Lorentzian.Basic

/-! # Chronological and causal futures and the push-up property -/

@[expose] public section

open Set
open scoped Manifold ContDiff

namespace WantedExt.Physics

/-- **Chronological and causal futures and the push-up property.** Let `S` be a spacetime on a
smooth manifold `M` without boundary: a Lorentzian metric $g$ of signature $(-, +, \dots, +)$ with
its Levi-Civita connection and a time orientation $T$. A tangent vector is future-directed
timelike (`IsFutureTimelike`) when $g(v, v) < 0$ and $g(v, T) < 0$, and future-directed causal
(`IsFutureCausal`) when $v \ne 0$, $g(v, v) \le 0$ and $g(v, T) < 0$.

A piecewise smooth future-directed timelike curve on $[0, 1]$ is a map `γ : ℝ → M`, continuous on
$[0, 1]$, with a finite set of break points such that on every $[a, b] \subseteq [0, 1]$ with no
break point in $(a, b)$, `γ` is $C^\infty$ and every velocity of `γ` restricted to $[a, b]$
(one-sided at $a$ and $b$) is future-directed timelike. This is the convention of
`Lorentzian.Spacetime.IsFutureTimelikeCurve`, on $[0, 1]$ instead of all of `ℝ`. A piecewise
smooth future-directed causal curve is the same with future-directed causal velocities, which are
nowhere zero.

The specification has two relations on `M`:
* `p ≪ q`, the chronological relation ($q \in I^+(p)$), holds exactly when some piecewise smooth
  future-directed timelike curve has `γ 0 = p` and `γ 1 = q`;
* `p ≤ q`, the causal relation ($q \in J^+(p)$), holds exactly when `p = q` or some piecewise
  smooth future-directed causal curve has `γ 0 = p` and `γ 1 = q`.

The pasts are the reversed relations, $I^-(p) = \{q : q \ll p\}$ and $J^-(p) = \{q : q \le p\}$,
since reversing a past-directed curve gives a future-directed one. The relations satisfy:
* openness: the chronological relation $\{(p, q) : p \ll q\}$ is open in $M \times M$;
* the push-up lemma: if $p \ll q$ and $q \le r$, or $p \le q$ and $q \ll r$, then $p \ll r$;
* closure: $J^+(p) \subseteq \overline{I^+(p)}$ for every $p$.

The page's further claims follow from these clauses and are not stated separately: $I^+(p)$ and
$I^-(p)$ are open as slices of the open relation, $I^+(p) \subseteq J^+(p)$ because a
future-directed timelike vector is future-directed causal, and the set form
$I^+(J^+(p)) = J^+(I^+(p)) = I^+(p)$ of the push-up lemma, with $I^\pm(S)$ and $J^\pm(S)$ the
unions over $p \in S$, comes from the two push-up clauses and $p \le p$.

The page's setting also has `M` connected and of dimension at least `2`. The specification holds
without them, so `_hconn` and `_hdim` carry a leading underscore.

Source: E. Minguzzi and M. Sánchez, "The causal hierarchy of spacetimes", in *Recent developments
in pseudo-Riemannian geometry*, ESI Lect. Math. Phys., Eur. Math. Soc. (2008), 299–358, read in
arXiv:gr-qc/0609119v3: §2.1 (Definitions 2.1 and 2.5, and piecewise smooth curves on $[a, b]$
whose two lateral velocities at each break lie in one cone), §2.3 (the relations $\ll$ and $\le$,
and the pasts by reversal), Proposition 2.16 (the chronological relation is open in $M \times M$)
and the paragraph after it in §2.4 (the push-up property and $J^+(p) \subseteq \overline{I^+(p)}$),
<https://arxiv.org/abs/gr-qc/0609119>. -/
public def_wanted chronologicalCausalFutures
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [_hconn : ConnectedSpace M] (S : Lorentzian.Spacetime I M)
    (_hdim : 2 ≤ Module.finrank ℝ E) :
    let IsTimelikeCurve : (ℝ → M) → Prop := fun γ =>
      ContinuousOn γ (Icc 0 1) ∧ ∃ B : Set ℝ, B.Finite ∧
        ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Disjoint (Ioo a b) B →
          ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b) ∧
            ∀ t ∈ Icc a b,
              S.IsFutureTimelike (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t (1 : ℝ))
    let IsCausalCurve : (ℝ → M) → Prop := fun γ =>
      ContinuousOn γ (Icc 0 1) ∧ ∃ B : Set ℝ, B.Finite ∧
        ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Disjoint (Ioo a b) B →
          ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b) ∧
            ∀ t ∈ Icc a b,
              S.IsFutureCausal (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t (1 : ℝ))
    { rel : (M → M → Prop) × (M → M → Prop) //
      let (chron, caus) := rel
      (∀ p q, chron p q ↔ ∃ γ : ℝ → M, IsTimelikeCurve γ ∧ γ 0 = p ∧ γ 1 = q) ∧
      (∀ p q, caus p q ↔ p = q ∨ ∃ γ : ℝ → M, IsCausalCurve γ ∧ γ 0 = p ∧ γ 1 = q) ∧
      IsOpen {x : M × M | chron x.1 x.2} ∧
      (∀ p q r, chron p q → caus q r → chron p r) ∧
      (∀ p q r, caus p q → chron q r → chron p r) ∧
      ∀ p, {q | caus p q} ⊆ closure {q | chron p q} }

end WantedExt.Physics
