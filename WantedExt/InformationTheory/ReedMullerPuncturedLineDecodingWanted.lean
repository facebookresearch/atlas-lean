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
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Probability.Distributions.Uniform

/-!
# Local decoding of Reed–Muller codes from punctured lines
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller

open MeasureTheory

/-- **Local decoding of Reed–Muller codes from punctured lines.** Let `F` be a finite field
with `q` elements and decidable equality, and let `m d : ℕ` satisfy `d < q - 1`.
For every received word `w`, point `x`, and direction `v`, interpolate the values
`w (x + λ • v)` at the `q - 1` nonzero field elements with the unique polynomial `h`
of degree at most `q - 2`, and return `h.eval 0`. If `w` differs from a codeword `f`
on at most a real fraction `δ` of the `q ^ m` positions, the probability of returning
`f x` is at least `1 - (q - 1) * δ` under the uniform distribution on all directions,
including zero, with the full power-set measurable space. No positive-dimension assumption
is needed; zero direction repeats one query location while the interpolation nodes remain distinct.

The field-generic `Lagrange.interpolate` supplies the interpolation polynomial;
`Lagrange.evalInterpolant` is its real-valued specialization. The existing evaluation
code and its `distance_bounds` prerequisite are imported without assuming a distance bound.

Sources: S. Yekhanin, “Locally Decodable Codes”, Foundations and Trends in Theoretical
Computer Science 6(3), 2012, §2.2.1, Proposition 2.4 and its proof (stated for positive `n`
and `d`; applied here with `n = m` and `d + 1 = q - 1` to `RM_q(m, d) ⊆ RM_q(m, q - 2)`);
S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
Press, 2009; V. Guruswami, A. Rudra, and M. Sudan, *Essential Coding Theory*, draft book,
2019. -/
theorem_wanted localDecodingFromPuncturedLines {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (m d : ℕ) (hd : d < Fintype.card F - 1) :
    letI : MeasurableSpace (Fin m → F) := ⊤
    let q := Fintype.card F
    let S := (Finset.univ : Finset F).erase 0
    let h := fun (w : (Fin m → F) → F) (x v : Fin m → F) =>
      Lagrange.interpolate S (fun t : F => t) (fun t => w (x + t • v))
    let decode := fun (w : (Fin m → F) → F) (x v : Fin m → F) => (h w x v).eval 0
    S.card = q - 1 ∧
    (∀ (w : (Fin m → F) → F) (x v : Fin m → F),
      (h w x v).degree ≤ (q - 2 : ℕ) ∧
      (∀ t : F, t ≠ 0 → (h w x v).eval t = w (x + t • v)) ∧
      (∀ g : Polynomial F, g.degree ≤ (q - 2 : ℕ) →
        (∀ t : F, t ≠ 0 → g.eval t = w (x + t • v)) → g = h w x v)) ∧
    (∀ f : (Fin m → F) → F, f ∈ code F (Fin m) d →
      ∀ (w : (Fin m → F) → F) (δ : ℝ), (hammingDist w f : ℝ) / (q : ℝ) ^ m ≤ δ →
        ∀ x : Fin m → F,
          1 - (q - 1 : ℕ) * δ ≤
            (Measure.uniformOfFinset (Finset.univ : Finset (Fin m → F))).real
              {v | decode w x v = f x})

end Cslib.CodingTheory.ReedMuller
