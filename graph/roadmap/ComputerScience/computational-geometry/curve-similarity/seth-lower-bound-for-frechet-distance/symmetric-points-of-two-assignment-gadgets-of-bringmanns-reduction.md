# Symmetric points of two assignment gadgets of Bringmann's reduction

Take $\varepsilon = 1/1000$, the sets $A_1$, $A_2$, the clause gadgets $\mathrm{CG}(a_k, i)$, the points $r_1$, $r_2$ and the assignment gadgets of [assignment gadgets of Bringmann's reduction](assignment-gadgets-of-bringmanns-reduction.md). Fix $a_1 \in A_1$ and $a_2 \in A_2$, and for $k \in \{1, 2\}$ let $\gamma_k : [0, M] \to \mathbb R^2$ be the curve with $\gamma_k(0) = r_k$ and $\gamma_k(i) = \mathrm{CG}(a_k, i)$ for $i = 1, \dots, M$, affine on each interval $[i - 1, i]$; it runs through the points of $\mathrm{AG}(a_k)$ in order. Distances are measured in the Euclidean norm $\|\cdot\|$ of the plane.

**Theorem (Bringmann).** For all $s, u \in [0, M]$ with $\|\gamma_1(s) - \gamma_2(u)\| \le 1 + \varepsilon$, both $\|\gamma_2(u) - \gamma_2(s)\| \le \tfrac19$ and $\|\gamma_1(u) - \gamma_1(s)\| \le \tfrac19$.

## Depends on

- [Clause gadgets of Bringmann's reduction](clause-gadgets-of-bringmanns-reduction.md)
- [Assignment gadgets of Bringmann's reduction](assignment-gadgets-of-bringmanns-reduction.md)

## Proof depends on

None.

## Sources

- K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used: the Euclidean norm (§2, p. 6); Lemma 3.6 with its proof (§3.2, p. 10). Conventions: the source writes $\mathrm{sym}(\gamma_1(s))$ for $\gamma_2(s)$ and $\mathrm{sym}(\gamma_2(u))$ for $\gamma_1(u)$, calling these the symmetric points. <https://arxiv.org/abs/1404.1448v2>
