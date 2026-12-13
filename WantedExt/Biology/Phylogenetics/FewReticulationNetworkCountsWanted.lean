/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Exact counts of tree-child and normal networks with few reticulations

Fuchs, Gittenberger and Mansouri give, for $k = 1, 2, 3$ reticulation vertices, the exponential
generating functions of the vertex-labelled tree-child and normal networks,

$$\star_k(z) = z\,\frac{\tilde a_k^{[\star]}(z^2) - \tilde b_k^{[\star]}(z^2)\sqrt{1 - 2z^2}}
{(1 - 2z^2)^{2k - 1/2}}, \qquad \star \in \{T, N\},$$

the explicit counts they yield,

$$\star_{k,2n+1} = (2n+1)!\Bigl(2^{-n}\binom{2n}{n}\tilde r_k^{[\star]}(n)
- 2^n\,\tilde p_k^{[\star]}(n)\Bigr), \qquad
\tilde\star_{k,\ell} = \frac{\ell!}{(2\ell + 2k - 1)!}\,\star_{k,\,2\ell + 2k - 1},$$

and a labelling theorem: a network with $\ell$ leaves admits exactly $\ell!\,2^{-f}$ distinct
leaf labellings, where $f$ counts its independent vertices and independent pairs of vertices.
The networks and the four counts are
`Domains.Biology.Phylogenetics.FewReticulationNetworkCounts`.

The source defines the independent vertices and pairs through drawings of the network and a
symmetry line, which this module does not formalize. Its labelling theorem is stated in the
equivalent form its proof uses: the leaf labellings of a network are the orbit of the
permutations of its labels, whose stabilizer $F(\tilde N)$ has $2^f$ elements, so the number of
labellings times the number of label symmetries is $\ell!$ and the number of label symmetries
is a power of two. The exponent is not identified with the source's $f$ here.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", Australasian
  Journal of Combinatorics 81 (2021), 257–282, <https://ajc.maths.uq.edu.au/v81.p257>;
  arXiv:2006.15784, <https://doi.org/10.48550/arXiv.2006.15784>, whose numbering is used here:
  Eqs. (3) and (5) with Theorems 1 and 2 (the generating functions), Eqs. (4) and (6) with
  Theorems 3 and 4 of Section 2 (the coefficients), and the Appendix with its Theorem and
  Corollary (the labelling).
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

/-! ### The exponential generating functions -/

/-- **The number of vertices of a binary phylogenetic network** (Fuchs, Gittenberger and
Mansouri, Section 1). A network with $\ell$ leaves and $k$ reticulation vertices has
$2\ell + 2k - 1$ vertices.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the degrees of the four kinds of vertex, which give this count). -/
theorem_wanted card_of_isNetwork {V : Type*} [Fintype V] {G : Digraph V} {r : V}
    (h : IsNetwork G r) :
    Fintype.card V + 1 = 2 * leafCount G + 2 * reticulationCount G

/-- **Generating functions of tree-child networks with one, two or three reticulations**
(Fuchs, Gittenberger and Mansouri, Eq. (3) with Theorem 1). For $k = 1, 2, 3$ and every real
$z$ with $2z^2 < 1$, the exponential generating function $T_k(z) = \sum_n T_{k,n} z^n/n!$ of the
vertex-labelled tree-child networks with $k$ reticulation vertices is

$$T_k(z) = z\,\frac{\tilde a_k^{[T]}(z^2) - \tilde b_k^{[T]}(z^2)\sqrt{1 - 2z^2}}
{(1 - 2z^2)^{2k - 1/2}},$$

with $\tilde a_1^{[T]}(z) = \tilde b_1^{[T]}(z) = z$; $\tilde a_2^{[T]}(z) = -z^4 + 8z^3$ and
$\tilde b_2^{[T]}(z) = 8z^3$; $\tilde a_3^{[T]}(z) = -35z^6 + 175z^5$ and
$\tilde b_3^{[T]}(z) = 34z^6 + 175z^5$. The sums converge for such $z$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (3) and Theorem 1, whose polynomials for $k = 2, 3$ correct those of the earlier
asymptotic study. -/
theorem_wanted hasSum_treeChildGeneratingFunction (z : ℝ) (hz : 2 * z ^ 2 < 1) :
    (HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 1 n : ℝ) * z ^ n / n.factorial)
      (z * (z ^ 2 - z ^ 2 * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((3 : ℝ) / 2))) ∧
    (HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 2 n : ℝ) * z ^ n / n.factorial)
      (z * ((-(z ^ 2) ^ 4 + 8 * (z ^ 2) ^ 3) - 8 * (z ^ 2) ^ 3 * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((7 : ℝ) / 2))) ∧
    HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 3 n : ℝ) * z ^ n / n.factorial)
      (z * ((-35 * (z ^ 2) ^ 6 + 175 * (z ^ 2) ^ 5) -
          (34 * (z ^ 2) ^ 6 + 175 * (z ^ 2) ^ 5) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((11 : ℝ) / 2))

/-- **Generating functions of normal networks with one, two or three reticulations** (Fuchs,
Gittenberger and Mansouri, Eq. (5) with Theorem 2). For $k = 1, 2, 3$ and every real $z$ with
$2z^2 < 1$, the exponential generating function $N_k(z) = \sum_n N_{k,n} z^n/n!$ of the
vertex-labelled normal networks with $k$ reticulation vertices has the same shape as for
tree-child networks, with $\tilde a_1^{[N]}(z) = 2 - 3z$ and $\tilde b_1^{[N]}(z) = 2 - z$;
$\tilde a_2^{[N]}(z) = 11z^4 - 66z^3 + 50z^2 - 8z$ and
$\tilde b_2^{[N]}(z) = -28z^3 + 42z^2 - 8z$;
$\tilde a_3^{[N]}(z) = 877z^6 - 3065z^5 + 2392z^4 - 628z^3 + 64z^2$ and
$\tilde b_3^{[N]}(z) = 110z^6 - 1455z^5 + 1860z^4 - 564z^3 + 64z^2$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (5) and Theorem 2, whose polynomials for $k = 2, 3$ correct those of the earlier
asymptotic study. -/
theorem_wanted hasSum_normalGeneratingFunction (z : ℝ) (hz : 2 * z ^ 2 < 1) :
    (HasSum (fun n : ℕ => (vertexLabelledNormalCount 1 n : ℝ) * z ^ n / n.factorial)
      (z * ((2 - 3 * z ^ 2) - (2 - z ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((3 : ℝ) / 2))) ∧
    (HasSum (fun n : ℕ => (vertexLabelledNormalCount 2 n : ℝ) * z ^ n / n.factorial)
      (z * ((11 * (z ^ 2) ^ 4 - 66 * (z ^ 2) ^ 3 + 50 * (z ^ 2) ^ 2 - 8 * z ^ 2) -
          (-28 * (z ^ 2) ^ 3 + 42 * (z ^ 2) ^ 2 - 8 * z ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((7 : ℝ) / 2))) ∧
    HasSum (fun n : ℕ => (vertexLabelledNormalCount 3 n : ℝ) * z ^ n / n.factorial)
      (z * ((877 * (z ^ 2) ^ 6 - 3065 * (z ^ 2) ^ 5 + 2392 * (z ^ 2) ^ 4 - 628 * (z ^ 2) ^ 3 +
            64 * (z ^ 2) ^ 2) -
          (110 * (z ^ 2) ^ 6 - 1455 * (z ^ 2) ^ 5 + 1860 * (z ^ 2) ^ 4 - 564 * (z ^ 2) ^ 3 +
            64 * (z ^ 2) ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((11 : ℝ) / 2))

/-! ### The explicit counts -/

/-- **Explicit counts of tree-child networks with one, two or three reticulations** (Fuchs,
Gittenberger and Mansouri, Eq. (4) with Theorem 3). Extracting the coefficients of the
generating functions,

$$T_{k,2n+1} = (2n+1)!\Bigl(2^{-n}\binom{2n}{n}\tilde r_k^{[T]}(n)
- 2^n\,\tilde p_k^{[T]}(n)\Bigr),$$

with $\tilde r_1^{[T]}(n) = n$ and $\tilde p_1^{[T]}(n) = \tfrac12$;
$\tilde r_2^{[T]}(n) = \frac{n(n-1)(n-2)(3n-1)}{3(2n-1)}$ and
$\tilde p_2^{[T]}(n) = \tfrac12 (n-1)(n-2)$;
$\tilde r_3^{[T]}(n) = \frac{n^2(n-1)(n-2)(n-3)(n-4)}{3(2n-1)}$ and
$\tilde p_3^{[T]}(n) = \tfrac{1}{192}(n-2)(n-3)(n-4)(48n-65)$. The formulas are stated for
$n \ge 1$ when $k = 1, 2$ and for $n \ge 2$ when $k = 3$, where the source prints no range: at
$n = 1$ the $k = 3$ right-hand side is $-\tfrac{17}{16}\cdot 3!$ rather than the count $0$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (4) and Theorem 3; the range of $n$ is derived here from the generating functions of
Theorem 1. -/
theorem_wanted vertexLabelledTreeChildCount_eq (n : ℕ) (hn : 1 ≤ n) :
    ((vertexLabelledTreeChildCount 1 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n * n - 2 ^ n * (1 / 2))) ∧
    ((vertexLabelledTreeChildCount 2 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
            ((n * (n - 1) * (n - 2) * (3 * n - 1)) / (3 * (2 * n - 1))) -
          2 ^ n * ((1 / 2) * (n - 1) * (n - 2)))) ∧
    (2 ≤ n →
      (vertexLabelledTreeChildCount 3 (2 * n + 1) : ℚ) =
        (2 * n + 1).factorial *
          ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
              ((n ^ 2 * (n - 1) * (n - 2) * (n - 3) * (n - 4)) / (3 * (2 * n - 1))) -
            2 ^ n * ((1 / 192) * (n - 2) * (n - 3) * (n - 4) * (48 * n - 65))))

/-- **Explicit counts of normal networks with one, two or three reticulations** (Fuchs,
Gittenberger and Mansouri, Eq. (6) with Theorem 4). With the same shape as for tree-child
networks, $\tilde r_1^{[N]}(n) = n + 2$ and $\tilde p_1^{[N]}(n) = \tfrac32$;
$\tilde r_2^{[N]}(n) = \frac{n(3n-7)(n^2+9n-4)}{3(2n-1)}$ and
$\tilde p_2^{[N]}(n) = \tfrac12 (n+1)(3n-7)$;
$\tilde r_3^{[N]}(n) = \frac{n(n-1)(n^4 + 15n^3 - 158n^2 + 324n + 40)}{3(2n-1)}$ and
$\tilde p_3^{[N]}(n) = \tfrac{1}{192}(144n^4 - 751n^3 - 1089n^2 + 9106n - 7080)$, for $n \ge 1$
when $k = 1, 2$ and $n \ge 2$ when $k = 3$: at $n = 1$ the $k = 3$ right-hand side is
$-\tfrac{55}{16}\cdot 3!$ rather than the count $0$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (6) and Theorem 4; the range of $n$ is derived here from the generating functions of
Theorem 2. -/
theorem_wanted vertexLabelledNormalCount_eq (n : ℕ) (hn : 1 ≤ n) :
    ((vertexLabelledNormalCount 1 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n * (n + 2) - 2 ^ n * (3 / 2))) ∧
    ((vertexLabelledNormalCount 2 (2 * n + 1) : ℚ) =
      (2 * n + 1).factorial *
        ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
            ((n * (3 * n - 7) * (n ^ 2 + 9 * n - 4)) / (3 * (2 * n - 1))) -
          2 ^ n * ((1 / 2) * (n + 1) * (3 * n - 7)))) ∧
    (2 ≤ n →
      (vertexLabelledNormalCount 3 (2 * n + 1) : ℚ) =
        (2 * n + 1).factorial *
          ((2 : ℚ) ^ (-(n : ℤ)) * (2 * n).choose n *
              ((n * (n - 1) * (n ^ 4 + 15 * n ^ 3 - 158 * n ^ 2 + 324 * n + 40)) /
                (3 * (2 * n - 1))) -
            2 ^ n * ((1 / 192) *
              (144 * n ^ 4 - 751 * n ^ 3 - 1089 * n ^ 2 + 9106 * n - 7080))))

/-- **Leaf-labelled counts from vertex-labelled ones** (Fuchs, Gittenberger and Mansouri, the
displays after Eqs. (4) and (6)). A network with $\ell$ leaves and $k$ reticulation vertices has
$2\ell + 2k - 1$ vertices, and

$$\tilde T_{k,\ell} = \frac{\ell!}{(2\ell + 2k - 1)!}\,T_{k,\,2\ell + 2k - 1}, \qquad
\tilde N_{k,\ell} = \frac{\ell!}{(2\ell + 2k - 1)!}\,N_{k,\,2\ell + 2k - 1}.$$

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1, the displays following Eq. (4) and Eq. (6). -/
theorem_wanted leafLabelledCount_eq (k ℓ : ℕ) :
    (leafLabelledTreeChildCount k ℓ : ℚ) =
      (ℓ.factorial : ℚ) / ((2 * ℓ + 2 * k - 1).factorial : ℚ) *
        (vertexLabelledTreeChildCount k (2 * ℓ + 2 * k - 1) : ℚ) ∧
    (leafLabelledNormalCount k ℓ : ℚ) =
      (ℓ.factorial : ℚ) / ((2 * ℓ + 2 * k - 1).factorial : ℚ) *
        (vertexLabelledNormalCount k (2 * ℓ + 2 * k - 1) : ℚ)

/-- **Leaf-labelled tree-child networks with one reticulation** (Fuchs, Gittenberger and
Mansouri, Theorem 3(i) with the display after Eq. (4)). For $\ell \ge 1$,

$$\tilde T_{1,\ell} = \ell!\Bigl(\frac{\ell}{2^{\ell}}\binom{2\ell}{\ell}
- 2^{\ell - 1}\Bigr),$$

so that $\tilde T_{1,3} = 21$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Theorem 3(i) with the display after Eq. (4), as the formula of Zhang that they recover. -/
theorem_wanted leafLabelledTreeChildCount_one (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (leafLabelledTreeChildCount 1 ℓ : ℚ) =
      (ℓ.factorial : ℚ) *
        ((ℓ : ℚ) / 2 ^ ℓ * ((2 * ℓ).choose ℓ : ℚ) - 2 ^ (ℓ - 1)) ∧
      leafLabelledTreeChildCount 1 3 = 21

/-! ### Labelling the leaves

The source's labelling theorem counts the leaf labellings of a network as $\ell!\,2^{-f}$,
where $f$ is the number of its independent vertices and independent pairs of vertices, notions
it defines through drawings of the network and reflection about a symmetry line. That reading
of a drawing is not formalized here, so the two statements below are the steps of its proof
that stand without it: the orbit–stabilizer identity the source gets from Burnside's lemma,
and that the stabilizer has two-power order. Neither states the source's theorem, whose
exponent is $f$.
-/

/-- **Labellings against label symmetries** (Fuchs, Gittenberger and Mansouri, Appendix, the
Burnside step). For a network with $\ell$ labelled leaves, the number of leaf-labelled networks
its relabellings give, times the number of permutations of the labels that leave it unchanged,
is $\ell!$; that second number, the order of the stabilizer, is a power of two. The first
conjunct holds of any leaf-labelled digraph; the second needs the network, whose vertices have
at most two children. This is not the source's theorem, which identifies the exponent with the
number $f$ of independent vertices and independent pairs of vertices.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Appendix, the Burnside identity $|P(N)| = \ell!/|F(\tilde N)|$ and the Theorem's
$|F(\tilde N)| = 2^f$, of which the two-power order alone is stated here; the source does not
state these two steps separately. -/
theorem_wanted relabellings_mul_labelSymmetries {m ℓ : ℕ} (p : LeafLabelled m ℓ)
    (hp : IsNetwork p.val.1 p.val.2.1) :
    relabellings p * labelSymmetries p = ℓ.factorial ∧
      ∃ f : ℕ, labelSymmetries p = 2 ^ f

/-- **Counts of a label-closed class have a power of two as denominator** (Fuchs, Gittenberger
and Mansouri, Appendix, Corollary). Let $\mathcal C$ be a finite set of leaf-labelled networks
with $\ell$ labelled leaves, closed under relabelling the leaves along a permutation and under
isomorphisms fixing the root and the labels. Then the number of its isomorphism classes,
divided by $\ell!$, is a fraction whose denominator is a power of two.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Appendix, Corollary. -/
theorem_wanted exists_card_div_factorial_eq {m ℓ : ℕ} (C : Finset (LeafLabelled m ℓ))
    (hC : ∀ p ∈ C, IsNetwork p.val.1 p.val.2.1)
    (hiso : ∀ p ∈ C, ∀ q : LeafLabelled m ℓ, LeafLabelledIso p q → q ∈ C)
    (hclosed : ∀ p ∈ C, ∀ π : Equiv.Perm (Fin ℓ), ∀ q : LeafLabelled m ℓ,
      q.val.1 = p.val.1 → q.val.2.1 = p.val.2.1 → q.val.2.2 = p.val.2.2 ∘ π → q ∈ C) :
    ∃ (a j : ℕ),
      (Nat.card (Quot fun x y : {p : LeafLabelled m ℓ // p ∈ C} =>
          LeafLabelledIso x.val y.val) : ℚ) / (ℓ.factorial : ℚ) = (a : ℚ) / 2 ^ j

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
