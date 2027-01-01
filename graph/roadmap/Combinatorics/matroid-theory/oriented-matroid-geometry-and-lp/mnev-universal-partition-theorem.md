# Mnëv's universal partition theorem for planar point configurations

For every partition of $\mathbb{R}^n$ by the sign patterns of finitely many integer polynomials there is one finite set with a family of sign maps on its triples, sharing a basis, whose realization spaces form a family stably equivalent to the partition.

Let $n \ge 1$ and $m \ge 1$, let $V \subseteq \mathbb{R}^n$ be a [primary basic semialgebraic set](primary-basic-semialgebraic-sets.md), and let $f_1, \dots, f_m \in \mathbb{Z}[x_1, \dots, x_n]$. For each sign vector $\sigma \in \{-1, 0, +1\}^m$ put

$$
V_\sigma = \{v \in V : \operatorname{sgn} f_i(v) = \sigma_i \text{ for } i = 1, \dots, m\}.
$$

The sets $V_\sigma$ are pairwise disjoint primary basic semialgebraic sets, some possibly empty, and the family $(V_\sigma)_{\sigma \in \{-1, 0, +1\}^m}$, in a fixed order of the sign vectors, is the **partition** of $V$ induced by $f_1, \dots, f_m$.

**Theorem.** For every partition $\mathcal{V} = (V_\sigma)_{\sigma \in \{-1, 0, +1\}^m}$ of $\mathbb{R}^n$ induced by polynomials $f_1, \dots, f_m \in \mathbb{Z}[x_1, \dots, x_n]$, there are a finite set $X$, alternating maps $\chi_\sigma \colon X^3 \to \{-1, 0, +1\}$ for $\sigma \in \{-1, 0, +1\}^m$ and one triple $B \in X^3$ with $\chi_\sigma(B) = +1$ for every $\sigma$, such that the family of [realization spaces](realization-space-of-a-planar-sign-map.md) $(\mathcal{R}(\chi_\sigma, B))_{\sigma}$ is [stably equivalent](stable-equivalence-of-semialgebraic-families.md) to $\mathcal{V}$.

## Remarks

The source's claims beyond the statement above. The source presents the theorem as Mnëv's universal partition theorem for oriented matroids and gives a complete proof of it (Richter-Gebert 1995, abstract, p. 1).

## Expansion

A complete expansion follows the proof in Richter-Gebert (1995), §§3–4, pp. 6–14, with a page for each step:

- **Quadrilateral sets** (§3.1, Definition 3.1, p. 6): the quadrilateral ratio $q(a, b, c, d, e, f) = \frac{(a - d)(c - f)(e - b)}{(a - f)(c - b)(e - d)}$ of six points on a line, its invariance under projective maps, and the quadrilateral set relations $q(x, y, 0, x + y, \infty, \infty) = 1$ and $q(x, y, 1, x \cdot y, \infty, 0) = 1$ that encode addition and multiplication.
- **Reduction to $(1, \infty)^{2n}$** (§3.2, Lemma 3.2, p. 7): every partition of $\mathbb{R}^n$ is stably equivalent to a partition of $(1, \infty)^{2n}$, through one stable projection and one affine change of coordinates.
- **Computations of polynomials** (§3.2, Lemma 3.3, p. 9): a polynomial with natural number coefficients is computed from $1, x_1, \dots, x_n$ by elementary additions and multiplications whose intermediate values all exceed $1$ on inputs in $(1, \infty)^n$. The lemma as stated asks for a final value $x_k > 1$, so an expansion must settle how the constant polynomials $0$ and $1$ are handled, since they can occur as the positive and negative parts $f_i^+$ and $f_i^-$ to which Lemma 3.6 applies it.
- **Cluster normal form** (§3.2, Definition 3.5 and Lemma 3.6, pp. 10–11): every partition of $(1, \infty)^n$ is stably equivalent to a family of sets of totally ordered points $1 < y_1 < \cdots < y_N$ cut out by quadrilateral set relations $q_i(y) = 1$ and sign conditions $\operatorname{sgn}(\bar q_i(y) - 1) = \sigma_i$.
- **Geometric encoding** (§4, pp. 12–14, Figures 4 and 5): each quadrilateral set relation and each perturbed relation is realized by four new points added to a planar configuration, which fixes all orientations except the $m$ that encode the sign conditions; the choices of the new points are stable projections. The construction gives $\chi_\sigma = \chi[y]$, the chirotope of the configuration built from $y$, for every $y \in W_\sigma$, where $W_\sigma$ is the member of the cluster normal form that corresponds to $V_\sigma$, and a non-realizable $\chi_\sigma$ when $W_\sigma$ is empty (§4, p. 14).

## Depends on

- [Primary basic semialgebraic sets](primary-basic-semialgebraic-sets.md)
- [Realization space of a planar sign map](realization-space-of-a-planar-sign-map.md)
- [Stable equivalence of semialgebraic families](stable-equivalence-of-semialgebraic-families.md)

## Proof depends on

None.

## Sources

- Jürgen Richter-Gebert, "Mnëv's universality theorem revisited", *Séminaire Lotharingien de Combinatoire* 34 (1995), Article B34h, §2.2, Definition 2.4 and Theorem 2.5, pp. 4–5, and §§3–4, pp. 6–14, <https://www.mat.univie.ac.at/~slc/s/s34berlin.html>.
