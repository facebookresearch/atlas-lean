/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Combinatorics.HPolyhedronRecessionConeWanted

@[expose] public section

namespace Combinatorics

open Matrix
open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted (hPolyhedron)

/-- **Fourier–Motzkin elimination.** In a finite system `A x + d y ≤ b` over `ℝ`, the
projection onto `x` is described by retaining the rows with `d i = 0` and requiring every
lower bound for `y` to be at most every upper bound. Explicitly, for `d i > 0 > d j`, the
pair contributes `((A *ᵥ x) i - b i) / d i + ((A *ᵥ x) j - b j) / (-d j) ≤ 0`.
If either sign class is empty there are no pair constraints; no dimension, feasibility or
nonemptiness condition is imposed. Every real linear image of a finite H-polyhedron is also
an H-polyhedron, including projections eliminating more than one coordinate. If `A`, `d`
and `b` are rational, the one-coordinate projected polyhedron admits a finite system with
rational coefficients and right-hand sides, interpreted over `ℝ`.

Source: MIT OpenCourseWare, *Geometry of Linear Optimization III*, 6.251J, Fall 2009,
Lecture 4, slides 4–5 (the coordinate projection and linear image results); V. Kaibel,
*Basic Polyhedral Theory*, Wiley Encyclopedia of Operations Research and Management Science,
2011, Theorem 18 (numbering of arXiv:1001.2161v1). In Kaibel's displayed system the zero rows
are retained and the pair rows and right-hand sides are sums and products of input entries,
so these data are rational when the input data are rational. -/
public theorem_wanted fourierMotzkin_hPolyhedron :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (d b : Fin m → ℝ),
      Fin.init '' hPolyhedron (fun i ↦ Fin.snoc (A i) (d i)) b =
        {x : Fin n → ℝ | (∀ i, d i = 0 → (A *ᵥ x) i ≤ b i) ∧
          ∀ i j, 0 < d i → d j < 0 →
            ((A *ᵥ x) i - b i) / d i + ((A *ᵥ x) j - b j) / (-d j) ≤ 0}) ∧
    (∀ (m n k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
      (L : Matrix (Fin k) (Fin n) ℝ),
      ∃ (p : ℕ) (C : Matrix (Fin p) (Fin k) ℝ) (c : Fin p → ℝ),
        (fun x ↦ L *ᵥ x) '' hPolyhedron A b = hPolyhedron C c) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (d b : Fin m → ℚ),
      ∃ (p : ℕ) (C : Matrix (Fin p) (Fin n) ℚ) (c : Fin p → ℚ),
        Fin.init '' hPolyhedron (fun i ↦ Fin.snoc (fun j ↦ (A i j : ℝ)) (d i : ℝ))
            (fun i ↦ (b i : ℝ)) =
          hPolyhedron (C.map Rat.cast) (fun i ↦ (c i : ℝ)))

end Combinatorics
