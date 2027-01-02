# The Fréchet distance is at most the discrete Fréchet distance with simultaneous steps

Let $p = (p_1, \dots, p_n)$ and $q = (q_1, \dots, q_m)$ be sequences of points in $\mathbb R^d$ with $n, m \ge 1$, let $\pi_p : [0, 1] \to \mathbb R^d$ be the polygonal curve with $\pi_p((i - 1)/(n - 1)) = p_i$ for $i = 1, \dots, n$, affine between consecutive such times (the constant curve at $p_1$ when $n = 1$), and define $\pi_q$ likewise. Then $d_F(\pi_p, \pi_q) \le d_{dF}(p, q)$, where $d_F$ is the [Fréchet distance](../frechet-distance-of-curves.md) and $d_{dF}$ the [discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md).

## Depends on

- [Fréchet distance of curves](../frechet-distance-of-curves.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md)

## Proof depends on

- The walks form a nonempty finite set: one walk first raises $i$ from $1$ to $n$ and then $j$ from $1$ to $m$, and every walk has at most $n+m-2$ steps, each with three choices. So the minimum defining $d_{dF}(p,q)$ is attained by some walk (Mathlib, `Set.exists_min_image`).
- [Traversals of polygonal curves along a walk](traversals-of-polygonal-curves-along-a-walk.md): an optimal walk gives monotone traversals of $\pi_p$ and $\pi_q$ with leash at most $d_{dF}(p,q)$.
- [Monotone traversals bound the Fréchet distance](../monotone-traversals-bound-the-frechet-distance.md): monotone traversals with leash at most $\delta$ give $d_F\le\delta$.

## Expansion

- Formalize the statement, derived here.

## Sources

- The result is derived here. K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used, supplies the definitions (§2, p. 6) and cites the inequality from the literature without proof (§2, p. 6). <https://arxiv.org/abs/1404.1448v2>
