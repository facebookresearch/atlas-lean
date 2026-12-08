/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.QaryReedMuller
public import MathlibExt.Analysis.Polynomial.Lagrange

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller

open scoped BigOperators

/-- **Line interpolant of a received word.** The polynomial defined by
$h(T) = \sum_{i=0}^{d} w(x + \nu_i v) L_i(T)$, where
$L_i(T) = \prod_{j \ne i} (\nu_i - \nu_j)^{-1}(T - \nu_j)$ and the product runs over
$j \in \{0, \dots, d\} \setminus \{i\}$. Field inverses use the convention $0^{-1} = 0$,
so this formula is defined even when nodes repeat. Only when `ν` is injective is this
asserted to be the unique polynomial of degree at most `d` matching all queried values
`w (x + ν i • v)` at the nodes `ν i`. -/
noncomputable def lineInterpolant {F : Type*} [Field F] {m d : ℕ}
    (ν : Fin (d + 1) → F) (w : (Fin m → F) → F) (x v : Fin m → F) :
    Polynomial F :=
  Lagrange.interpolate Finset.univ ν (fun i ↦ w (x + ν i • v))

/-- **Line decoder for Reed–Muller codes.** The value at `0` of `lineInterpolant ν w x v`. -/
noncomputable def lineDecode {F : Type*} [Field F] {m d : ℕ}
    (ν : Fin (d + 1) → F) (w : (Fin m → F) → F) (x v : Fin m → F) : F :=
  (lineInterpolant ν w x v).eval 0

/-- **Self-correction of Reed–Muller codes by interpolation along lines.** For a finite
field with $q$ elements, $d < q - 1$, and $d+1$ distinct nonzero nodes, interpolate the
received values $w(x+\nu_i v)$ by the unique polynomial of degree at most $d$ and output
its value at zero. If $w$ differs from a Reed–Muller codeword $p$ on at most a $\delta$
fraction of points, then at every $x$ the output equals $p(x)$ with probability at least
$1-(d+1)\delta$, for a uniform direction $v$ including zero. Fractions and probability
are real cardinality ratios; $\delta$ is any real upper bound on the error fraction.

The decoder's output is the sum of the queried values weighted by the Lagrange basis values at
zero, and every codeword is recovered exactly this way over any field with distinct nonzero
nodes. Over a finite field, each map `v ↦ x + ν i • v` is a bijection, and at most `d + 1`
times the number of corrupted points are bad directions at any fixed `x`. These weighted and
counting forms are refinements derived here.

Sources: S. Yekhanin, *Locally Decodable Codes*, Foundations and Trends in Theoretical
Computer Science 6(3), 2012, Section 2.2.1, Proposition 2.4 and its proof. -/
theorem_wanted self_correction_along_lines
    (F : Type*) [Field F] (m d : ℕ) (ν : Fin (d + 1) → F)
    (hν : Function.Injective ν) (hν0 : ∀ i, ν i ≠ 0) :
    (∀ (w : (Fin m → F) → F) (x v : Fin m → F),
      let h := lineInterpolant ν w x v
      h.natDegree ≤ d ∧
      (∀ i, h.eval (ν i) = w (x + ν i • v)) ∧
      (∀ g : Polynomial F, g.natDegree ≤ d →
        (∀ i, g.eval (ν i) = w (x + ν i • v)) → g = h) ∧
      lineDecode ν w x v =
        ∑ i : Fin (d + 1), (Lagrange.basis Finset.univ ν i).eval 0 * w (x + ν i • v)) ∧
    (∀ p : (Fin m → F) → F, p ∈ code F (Fin m) d →
      ∀ x v : Fin m → F,
        p x = ∑ i : Fin (d + 1),
          (Lagrange.basis Finset.univ ν i).eval 0 * p (x + ν i • v)) ∧
    (∀ [Fintype F] [DecidableEq F], d < Fintype.card F - 1 →
      ∀ p w : (Fin m → F) → F, p ∈ code F (Fin m) d →
        (∀ (i : Fin (d + 1)) (x : Fin m → F),
          Function.Bijective (fun v : Fin m → F ↦ x + ν i • v)) ∧
        (∀ x : Fin m → F,
          (Finset.univ.filter fun v : Fin m → F ↦ lineDecode ν w x v ≠ p x).card ≤
            (d + 1) * hammingDist w p) ∧
        (∀ δ : ℝ, (hammingDist w p : ℝ) / Fintype.card (Fin m → F) ≤ δ →
          ∀ x : Fin m → F,
            1 - (d + 1 : ℕ) * δ ≤
              ((Finset.univ.filter fun v : Fin m → F ↦ lineDecode ν w x v = p x).card : ℝ) /
                Fintype.card (Fin m → F)))

end Cslib.CodingTheory.ReedMuller
