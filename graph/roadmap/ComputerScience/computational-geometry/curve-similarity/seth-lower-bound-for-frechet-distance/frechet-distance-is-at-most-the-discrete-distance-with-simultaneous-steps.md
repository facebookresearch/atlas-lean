# The Fréchet distance is at most the discrete Fréchet distance with simultaneous steps

Let $p = (p_1, \dots, p_n)$ and $q = (q_1, \dots, q_m)$ be sequences of points in $\mathbb R^d$ with $n, m \ge 1$, let $\pi_p : [0, 1] \to \mathbb R^d$ be the polygonal curve with $\pi_p((i - 1)/(n - 1)) = p_i$ for $i = 1, \dots, n$, affine between consecutive such times (the constant curve at $p_1$ when $n = 1$), and define $\pi_q$ likewise. Then $d_F(\pi_p, \pi_q) \le d_{dF}(p, q)$, where $d_F$ is the [Fréchet distance](../frechet-distance-of-curves.md) and $d_{dF}$ the [discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md).

## Expansion

The result is derived here; its proof is in the description of the change that added this page. A good expansion adds pages for the traversals of $\pi_p$ and $\pi_q$ built from a walk, piecewise affine between consecutive pairs of the walk, the bound on their leash, and their approximation by reparameterizations.

## Depends on

- [Fréchet distance of curves](../frechet-distance-of-curves.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md)

## Proof depends on

None.

## Sources

- The result is derived here. K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used, supplies the definitions (§2, p. 6) and cites the inequality from the literature without proof (§2, p. 6). <https://arxiv.org/abs/1404.1448v2>
