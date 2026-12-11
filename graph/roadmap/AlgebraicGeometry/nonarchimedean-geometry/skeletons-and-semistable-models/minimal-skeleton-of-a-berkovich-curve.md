# Minimal canonical skeleton of a punctured Berkovich curve

For a smooth proper connected curve $X/K$ with marked points $D \subset X(K)$ satisfying $2g(X) - 2 + |D| > 0$, the skeleton $\Sigma(X, D)$ of the unique stable model is intrinsic and is a strong deformation retract of $(X \setminus D)^{\mathrm{an}}$.

Let $(K, |\cdot|)$ be a complete algebraically closed nontrivially valued non-Archimedean field, let $X$ be a smooth proper connected curve of genus $g$ over $K$, and let $D \subset X(K)$ be a finite set of $n$ points such that $2g - 2 + n > 0$ (hyperbolic Euler characteristic $\chi(X \setminus D) < 0$). Let $\mathcal{X}^{\mathrm{st}}$ be the unique stable model of $(X, D)$ over $K^\circ$, and let $\Sigma(X, D) \subset (X \setminus D)^{\mathrm{an}}$ be the union of $\Sigma(X, \mathcal{X}^{\mathrm{st}})$ and the open rays from the attachment vertices to the punctures $p \in D$. Then:

1. (**Minimality and intrinsicness.**) $\Sigma(X, D)$ is the intersection of $\Sigma(X, \mathcal{X}) \cup \{\text{rays to } D\}$ over all semistable models $\mathcal{X}$ of $(X, D)$, and equals the set of all points of $(X \setminus D)^{\mathrm{an}}$ that admit no open neighborhood in $(X \setminus D)^{\mathrm{an}}$ isomorphic to an open disk.
2. (**Canonical retraction.**) There is an intrinsic strong deformation retraction $\tau : (X \setminus D)^{\mathrm{an}} \to \Sigma(X, D)$.

For example, when $X = \mathbb{P}_K^1$ and $D = \{0, 1, \infty\}$ ($g = 0, n = 3$, $2g - 2 + n = 1 > 0$), $\Sigma(\mathbb{P}_K^1, \{0, 1, \infty\})$ consists of the Gauss point $\zeta_{0, 1}$ together with the three open rays emanating from $\zeta_{0, 1}$ toward $0$, $1$, and $\infty$.

## Depends on

- [Deligne–Mumford semistable reduction theorem for curves](semistable-reduction-theorem-for-curves.md)
- [Berkovich skeleton and strong deformation retraction for semistable curves](berkovich-skeleton-and-retraction-for-curves.md)
- [Genus decomposition formula for semistable curve skeletons](genus-formula-for-semistable-curve-skeletons.md)

## Proof depends on

- [Deligne–Mumford semistable reduction theorem for curves](semistable-reduction-theorem-for-curves.md)
- [Berkovich skeleton and strong deformation retraction for semistable curves](berkovich-skeleton-and-retraction-for-curves.md)

## Sources

- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Section 4.16 and Theorem 4.22, pp. 88–90.
