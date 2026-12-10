/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Face numbers of cyclic polytopes

The h-vector entries and the face numbers of the cyclic polytope `C(n, d)`, used by the upper bound
statements for simplicial spheres and polytopes
(`WantedExt/Combinatorics/UpperBoundSimplicialSpheresWanted.lean` and
`WantedExt/Geometry/Polytope/FaceNumbersWanted.lean`). They keep the namespace of the first.

Source: P. McMullen, "The maximum numbers of faces of a convex polytope", Mathematika 17 (1970),
179–184; R. P. Stanley, "The upper bound conjecture and Cohen–Macaulay rings", Studies in Appl.
Math. 54 (1975), 135–142.
-/

module

public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted
namespace Combinatorics
namespace UpperBoundSimplicialSpheresProblem

/-- **h-vector of the cyclic polytope.** For natural numbers $n$, $d$ and $j$, let
$m = \min(j, d - j)$; the value is $\binom{n - d - 1 + m}{m}$, where subtraction is truncated
at $0$. For $n \ge d + 1$ and $j \le d$ this is the entry $h_j$ of the h-vector of the cyclic
polytope $C(n, d)$, namely $h_j = \binom{n-d-1+j}{j}$ for $j \le d/2$ and $h_j = h_{d-j}$
otherwise. For $j > d$ the value is $1$. -/
def cyclicH (n d j : ℕ) : ℕ :=
  Nat.choose (n - d - 1 + min j (d - j)) (min j (d - j))

/-- **Face numbers of the cyclic polytope.** For natural numbers $n$, $d$ and $k$, the value is
$$
\sum_{j=0}^{k+1} \binom{d-j}{k+1-j} \binom{n-d-1+m_j}{m_j}, \qquad m_j = \min(j, d-j),
$$
where subtraction is truncated at $0$. The second binomial coefficient is the cyclic polytope
h-vector entry $h_j$, so for $k < d$ and $n \ge d + 1$ this sum is the inverse h-to-f transform
of the h-vector of the cyclic polytope $C(n, d)$, that is, the number of $k$-dimensional faces
of $C(n, d)$. -/
def cyclicPolytopeFaceCount (n d k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 2),
    Nat.choose (d - j) (k + 1 - j) * cyclicH n d j

end UpperBoundSimplicialSpheresProblem
end Combinatorics
end MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted
