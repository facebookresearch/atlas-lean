# Fréchet distance of the curves of Bringmann's reduction

Take $\varepsilon = 1/1000$, the formula $\varphi$ and the sequences $P_1$ and $P_2$ of [curves of Bringmann's reduction and their close vertex pairs](curves-of-bringmanns-reduction-and-their-close-vertex-pairs.md). For a sequence $p = (p_1, \dots, p_n)$ of points of the plane, with $n \ge 2$, let $\pi_p : [0, 1] \to \mathbb R^2$ be the polygonal curve with $\pi_p((i - 1)/(n - 1)) = p_i$ for $i = 1, \dots, n$, affine between consecutive such times, and let $d_F$ be the [Fréchet distance](../frechet-distance-of-curves.md) for the Euclidean norm.

**Theorem (Bringmann).** If $\varphi$ is satisfiable, then $d_F(\pi_{P_1}, \pi_{P_2}) \le 1$. If $d_F(\pi_{P_1}, \pi_{P_2}) \le 1 + \varepsilon$, then $\varphi$ is satisfiable.

## Depends on

- [Curves of Bringmann's reduction and their close vertex pairs](curves-of-bringmanns-reduction-and-their-close-vertex-pairs.md)
- [Fréchet distance of curves](../frechet-distance-of-curves.md)

## Proof depends on

- [Discrete Fréchet distance of the curves of Bringmann's reduction](discrete-frechet-distance-of-the-curves-of-bringmanns-reduction.md): for the first statement.
- [The Fréchet distance is at most the discrete Fréchet distance with simultaneous steps](frechet-distance-is-at-most-the-discrete-distance-with-simultaneous-steps.md): for the first statement.
- [Deciding whether the Fréchet distance is at most δ](../deciding-whether-the-frechet-distance-is-at-most-delta.md): for a monotone traversal of width at most $1 + \varepsilon$.
- [Curves of Bringmann's reduction and their close vertex pairs](curves-of-bringmanns-reduction-and-their-close-vertex-pairs.md): for the points of $P_1$ and $P_2$ near $s^*_2$ and $r_1$.
- [Symmetric points of two assignment gadgets of Bringmann's reduction](symmetric-points-of-two-assignment-gadgets-of-bringmanns-reduction.md): for the induction along the clause gadgets.

## Sources

- K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used: the Euclidean norm (§2, p. 6); Lemmas 3.7 and 3.9 with their proofs, including Claim 3.8 (§3.2, pp. 10–11). Conventions: the source's traversals are continuous non-decreasing surjective maps (§2, p. 6). <https://arxiv.org/abs/1404.1448v2>
