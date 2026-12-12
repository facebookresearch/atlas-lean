/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
import MathlibExt.Analysis.Convex.FenchelMoreau

/-!
# Epigraph reformulation equivalence and convexity characterization

For $f_0 \colon \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$, the epigraph
$\operatorname{epi} f_0 = \{(x, t) \in \mathbb{R}^n \times \mathbb{R} : f_0(x) \le t\}$ is
convex exactly when $f_0$ is convex, and closed exactly when $f_0$ is lower semicontinuous.
Minimizing $f_0$ over a set $C$ and minimizing $t$ over the pairs $(x, t)$ of the epigraph with
$x \in C$ have the same value in $[-\infty, \infty]$, and their optimal points correspond.

## Main results

- `MathlibExt.Analysis.Convex.EpigraphReformulation.epigraph_reformulation`

## References

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004), the
  authors' posting on the book site: Sections 3.1.1, 3.1.2, 3.1.7, 4.1.1 and 4.1.3 and
  Appendix A.3.3.
  <https://web.stanford.edu/~boyd/cvxbook/>
-/

open Set

namespace MathlibExt.Analysis.Convex.EpigraphReformulation

public section

/-- **Epigraph reformulation equivalence and convexity characterization.** Let $n$ be a natural
number, $C \subseteq \mathbb{R}^n$ a set, and $f_0 \colon \mathbb{R}^n \to [-\infty, \infty]$ a
function that never takes the value $-\infty$, that is, a function into
$\mathbb{R} \cup \{+\infty\}$, and that is proper: not identically $+\infty$. Let
$\operatorname{epi} f_0 = \{(x, t) \in \mathbb{R}^n \times \mathbb{R} : f_0(x) \le t\}$ be its
epigraph and $\operatorname{dom} f_0 = \{x : f_0(x) < +\infty\}$ its domain. Call $f_0$ convex
when $f_0(\theta x + (1 - \theta) y) \le \theta f_0(x) + (1 - \theta) f_0(y)$ for all
$x, y \in \mathbb{R}^n$ and $0 < \theta < 1$, where $c \cdot (+\infty) = +\infty$ for $c > 0$.
Consider the problem $(P)$ of minimizing $f_0(x)$ over $x \in C$, with value
$\operatorname{val}(P) = \inf_{x \in C} f_0(x)$, and its epigraph form $(P_{\mathrm{epi}})$ of
minimizing $t$ over the feasible pairs $(x, t) \in \operatorname{epi} f_0$ with $x \in C$, with
value $\operatorname{val}(P_{\mathrm{epi}})$, the infimum of these $t$; both values lie in
$[-\infty, \infty]$. A point $x^\star$ minimizes $f_0$ over $C$ when $f_0(x^\star) \le f_0(x)$
for every $x \in C$, and a pair $(x^\star, t^\star)$ is optimal for $(P_{\mathrm{epi}})$ when
$t^\star \le t$ for every feasible pair $(x, t)$. Then:

1. $f_0$ is convex if and only if $\operatorname{epi} f_0$ is a convex subset of
   $\mathbb{R}^n \times \mathbb{R}$, and $f_0$ is lower semicontinuous if and only if
   $\operatorname{epi} f_0$ is closed;
2. $\operatorname{val}(P) = \operatorname{val}(P_{\mathrm{epi}})$;
3. every $x \in C \cap \operatorname{dom} f_0$ gives the feasible pair $(x, f_0(x))$ of
   $(P_{\mathrm{epi}})$, whose objective value is $f_0(x)$, and every feasible pair $(x, t)$ has
   $x \in C \cap \operatorname{dom} f_0$ and $f_0(x) \le t$;
4. for $x^\star \in C \cap \operatorname{dom} f_0$, $x^\star$ minimizes $f_0$ over $C$ if and
   only if $(x^\star, f_0(x^\star))$ is optimal for $(P_{\mathrm{epi}})$;
5. every feasible pair $(x^\star, t^\star)$ that is optimal for $(P_{\mathrm{epi}})$ has
   $t^\star = f_0(x^\star)$, and $x^\star$ minimizes $f_0$ over $C$.

Properness belongs to the setting of the statement; no conclusion uses it.

Source: derived here, for the epigraph characterization of convexity and the epigraph form of a
problem in S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press
(2004), the authors' posting on the book site, which states these for a function $f$ that is
real on a domain $\operatorname{dom} f \subseteq \mathbb{R}^n$, with epigraph
$\{(x, t) : x \in \operatorname{dom} f,\ f(x) \le t\}$, called convex when
$\operatorname{dom} f$ is convex and the defining inequality holds on it (Section 3.1.1, p. 67),
which the source writes as the inequality above for the extension of $f$ by $+\infty$
(Section 3.1.2, p. 68): $f$ is convex if and only if its epigraph is convex (Section 3.1.7,
p. 75); $f$ is closed, that is, each sublevel set $\{x \in \operatorname{dom} f : f(x) \le \alpha\}$
with $\alpha \in \mathbb{R}$ is closed, if and only if its epigraph is closed (Appendix A.3.3,
pp. 639–640); and for the problem of minimizing $f_0(x)$ subject to constraints $f_i(x) \le 0$
and $h_i(x) = 0$, whose optimal points are the feasible points, the points of its domain that
satisfy the constraints, at which $f_0$ attains the optimal value (Section 4.1.1,
pp. 127–128), a pair $(x, t)$ is optimal for the epigraph form (4.11) if and only if $x$ is
optimal and $t = f_0(x)$ (Section 4.1.3, p. 134). Lower semicontinuity in place of closed
sublevel sets, a set $C$ in place of constraint functions, on which $f_0$ may take the value
$+\infty$, the equality of the optimal values in $[-\infty, \infty]$, and item 3 are derived
here.

Source: R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970), Section 4
(not read). -/
theorem epigraph_reformulation {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f₀ : EuclideanSpace ℝ (Fin n) → EReal) (hbot : ∀ x, f₀ x ≠ ⊥)
    (_hproper : ∃ x, f₀ x ≠ ⊤) :
    let epi : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | f₀ p.1 ≤ p.2}
    let dom : Set (EuclideanSpace ℝ (Fin n)) := {x | f₀ x ≠ ⊤}
    let feas : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | p ∈ epi ∧ p.1 ∈ C}
    ((∀ x y : EuclideanSpace ℝ (Fin n), ∀ θ : ℝ, 0 < θ → θ < 1 →
        f₀ (θ • x + (1 - θ) • y) ≤ (θ : EReal) * f₀ x + ((1 - θ : ℝ) : EReal) * f₀ y) ↔
      Convex ℝ epi) ∧
    (LowerSemicontinuous f₀ ↔ IsClosed epi) ∧
    (⨅ x ∈ C, f₀ x) = (⨅ p ∈ feas, (p.2 : EReal)) ∧
    (∀ x ∈ C ∩ dom, (x, (f₀ x).toReal) ∈ feas ∧ ((f₀ x).toReal : EReal) = f₀ x) ∧
    (∀ p ∈ feas, p.1 ∈ C ∩ dom ∧ f₀ p.1 ≤ p.2) ∧
    (∀ x ∈ C ∩ dom, IsMinOn f₀ C x ↔ IsMinOn Prod.snd feas (x, (f₀ x).toReal)) ∧
    (∀ p ∈ feas, IsMinOn Prod.snd feas p → (p.2 : EReal) = f₀ p.1 ∧ IsMinOn f₀ C p.1) := by
  intro epi dom feas
  -- `f₀` is the real number `(f₀ x).toReal` on its domain
  have hcoe : ∀ x ∈ dom, (((f₀ x).toReal : ℝ) : EReal) = f₀ x := fun x hx =>
    EReal.coe_toReal hx (hbot x)
  have hdom : ∀ x (t : ℝ), f₀ x ≤ t → x ∈ dom := fun x t h =>
    ne_top_of_le_ne_top (EReal.coe_ne_top t) h
  -- a point of `C ∩ dom` lifts to a feasible pair
  have hlift : ∀ x ∈ C ∩ dom, (x, (f₀ x).toReal) ∈ feas := fun x hx =>
    ⟨(hcoe x hx.2).ge, hx.1⟩
  -- every point of `C` has value at least that of an optimal pair
  have hbelow : ∀ p ∈ feas, (∀ q ∈ feas, p.2 ≤ q.2) → ∀ y ∈ C, (p.2 : EReal) ≤ f₀ y := by
    intro p _ hmin y hy
    by_cases hy' : f₀ y = ⊤
    · rw [hy']
      exact le_top
    · rw [← hcoe y hy']
      exact EReal.coe_le_coe_iff.2 (hmin _ (hlift y ⟨hy, hy'⟩))
  -- a positive multiple of a value other than `⊥` is not `⊥`
  have hne : ∀ (c : ℝ) (z : EReal), 0 < c → z ≠ ⊥ → (c : EReal) * z ≠ ⊥ := by
    intro c z hc hz
    induction z using EReal.rec with
    | bot => exact absurd rfl hz
    | coe r =>
      rw [← EReal.coe_mul]
      exact EReal.coe_ne_bot _
    | top =>
      rw [EReal.coe_mul_top_of_pos hc]
      simp
  refine ⟨⟨fun hconv => ?_, fun hepi => ?_⟩, ⟨fun hlsc => ?_, fun hcl => ?_⟩, ?_,
    fun x hx => ⟨hlift x hx, hcoe x hx.2⟩,
    fun p hp => ⟨⟨hp.2, hdom _ _ hp.1⟩, hp.1⟩, fun x hx => ?_, fun p hp hmin => ?_⟩
  · -- the inequality makes the epigraph convex
    rintro ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simpa using hx
    obtain rfl : b = 1 - a := by linarith
    have hxd := hdom x s hx
    have hyd := hdom y t hy
    have hgx : (f₀ x).toReal ≤ s := EReal.coe_le_coe_iff.1 ((hcoe x hxd).trans_le hx)
    have hgy : (f₀ y).toReal ≤ t := EReal.coe_le_coe_iff.1 ((hcoe y hyd).trans_le hy)
    have key := hconv x y a ha' (by linarith)
    rw [← hcoe x hxd, ← hcoe y hyd, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at key
    change f₀ (a • x + (1 - a) • y) ≤ ((a * s + (1 - a) * t : ℝ) : EReal)
    exact key.trans (EReal.coe_le_coe_iff.2 (by
      nlinarith [mul_le_mul_of_nonneg_left hgx ha'.le, mul_le_mul_of_nonneg_left hgy hb'.le]))
  · -- a convex epigraph gives the inequality
    intro x y θ h0 h1
    have h1' : 0 < 1 - θ := by linarith
    by_cases hx : f₀ x = ⊤
    · rw [hx, EReal.coe_mul_top_of_pos h0, EReal.top_add_of_ne_bot (hne _ _ h1' (hbot y))]
      exact le_top
    by_cases hy : f₀ y = ⊤
    · rw [hy, EReal.coe_mul_top_of_pos h1', EReal.add_top_of_ne_bot (hne _ _ h0 (hbot x))]
      exact le_top
    have hmem : ∀ z ∈ dom, (z, (f₀ z).toReal) ∈ epi := fun z hz => (hcoe z hz).ge
    have h := hepi (hmem x hx) (hmem y hy) h0.le h1'.le (by ring)
    change f₀ (θ • x + (1 - θ) • y) ≤
      ((θ * (f₀ x).toReal + (1 - θ) * (f₀ y).toReal : ℝ) : EReal) at h
    rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, hcoe x hx, hcoe y hy] at h
    exact h
  · -- a lower semicontinuous function has a closed epigraph
    exact MathlibExt.Analysis.Convex.FenchelMoreau.isClosed_epi_real f₀ hlsc
  · -- a closed epigraph makes the function lower semicontinuous
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y using EReal.rec with
    | bot =>
      convert isClosed_empty
      ext x
      simp [hbot x]
    | coe r =>
      exact hcl.preimage (continuous_id.prodMk continuous_const)
    | top =>
      convert isClosed_univ
      ext x
      simp
  · -- the two problems have the same value
    refine le_antisymm (le_iInf₂ fun p hp => (iInf₂_le p.1 hp.2).trans hp.1)
      (le_iInf₂ fun x hx => ?_)
    by_cases hx' : f₀ x = ⊤
    · rw [hx']
      exact le_top
    · rw [← hcoe x hx']
      exact iInf₂_le (x, (f₀ x).toReal) (hlift x ⟨hx, hx'⟩)
  · -- optimality of a point and of its lifted pair
    rw [isMinOn_iff, isMinOn_iff]
    constructor
    · intro hmin q hq
      exact EReal.coe_le_coe_iff.1 ((hcoe x hx.2).trans_le ((hmin _ hq.2).trans hq.1))
    · intro hmin y hy
      rw [← hcoe x hx.2]
      exact hbelow _ (hlift x hx) hmin y hy
  · -- an optimal pair sits on the graph, over an optimal point
    rw [isMinOn_iff] at hmin
    have hxd := hdom _ _ hp.1
    have h₁ : (f₀ p.1).toReal ≤ p.2 := EReal.coe_le_coe_iff.1 ((hcoe _ hxd).trans_le hp.1)
    have h₂ : p.2 ≤ (f₀ p.1).toReal := hmin _ (hlift p.1 ⟨hp.2, hxd⟩)
    have heq : (p.2 : EReal) = f₀ p.1 := by
      rw [← hcoe _ hxd, le_antisymm h₂ h₁]
    refine ⟨heq, isMinOn_iff.2 fun y hy => ?_⟩
    rw [← heq]
    exact hbelow p hp hmin y hy

end

end MathlibExt.Analysis.Convex.EpigraphReformulation
