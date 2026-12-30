# Assignment gadgets of Bringmann's reduction

Take $\varepsilon$, $\varphi$, $A_1$, $A_2$, $\mathrm{sat}$ and the clause gadgets as in [clause gadgets of Bringmann's reduction](clause-gadgets-of-bringmanns-reduction.md), write $p \circ q$ for the concatenation of finite sequences $p$ and $q$ of points of the plane, and let $d_{dF}$ be the [discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md). Set $r_1 = (-\tfrac13, \tfrac12)$ and $r_2 = (-\tfrac13, -\tfrac12)$, and for $k \in \{1, 2\}$ and $a_k \in A_k$ let the *assignment gadget* be the sequence $\mathrm{AG}(a_k) = (r_k, \mathrm{CG}(a_k, 1), \dots, \mathrm{CG}(a_k, M))$.

**Theorem (Bringmann).** Let $a_1 \in A_1$ and $a_2 \in A_2$. If $(a_1, a_2)$ satisfies $\varphi$, then $d_{dF}(\mathrm{AG}(a_1), \mathrm{AG}(a_2)) \le 1$. If $(a_1, a_2)$ does not satisfy $\varphi$, then $d_{dF}(\mathrm{AG}(a_1) \circ \pi_1, \mathrm{AG}(a_2) \circ \pi_2) \gt 1 + \varepsilon$ for all finite sequences $\pi_1$ and $\pi_2$ of points, possibly empty.

## Depends on

- [Clause gadgets of Bringmann's reduction](clause-gadgets-of-bringmanns-reduction.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md)

## Proof depends on

- [Clause gadgets of Bringmann's reduction](clause-gadgets-of-bringmanns-reduction.md)

## Sources

- K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used: concatenation (§2, p. 6); the assignment gadgets and Lemma 3.2 with its proof (§3.1, p. 8). <https://arxiv.org/abs/1404.1448v2>
