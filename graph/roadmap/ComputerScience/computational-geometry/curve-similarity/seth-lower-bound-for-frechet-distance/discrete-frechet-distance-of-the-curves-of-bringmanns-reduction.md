# Discrete Fréchet distance of the curves of Bringmann's reduction

Take $\varepsilon = 1/1000$, the formula $\varphi$ and the sequences $P_1$ and $P_2$ of [curves of Bringmann's reduction and their close vertex pairs](curves-of-bringmanns-reduction-and-their-close-vertex-pairs.md), and let $d_{dF}$ be the [discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md).

**Theorem (Bringmann).** If $\varphi$ is satisfiable, then $d_{dF}(P_1, P_2) \le 1$. If $d_{dF}(P_1, P_2) \le 1 + \varepsilon$, then $\varphi$ is satisfiable.

## Depends on

- [Curves of Bringmann's reduction and their close vertex pairs](curves-of-bringmanns-reduction-and-their-close-vertex-pairs.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md)

## Proof depends on

- [Clause gadgets of Bringmann's reduction](clause-gadgets-of-bringmanns-reduction.md): for walking the clause gadgets of a satisfying pair in parallel.
- [Assignment gadgets of Bringmann's reduction](assignment-gadgets-of-bringmanns-reduction.md): for the parallel walk of the assignment gadgets of a satisfying pair, and for the second statement.
- [Curves of Bringmann's reduction and their close vertex pairs](curves-of-bringmanns-reduction-and-their-close-vertex-pairs.md): for the pairs of points within distance $1$.

## Sources

- K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used: Lemmas 3.4 and 3.5 with their proofs (§3.1, p. 9). <https://arxiv.org/abs/1404.1448v2>
