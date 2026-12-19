# Signal matrices and observability in partial monitoring

For each action $c$ of a finite partial-monitoring game, form the signal matrix $S_c$ with rows indexed by $\sigma\in\Sigma$ and columns by $i\in[d]$. Its entry $(S_c)_{\sigma i}$ is $1$ when $\Phi_{ci}=\sigma$ and $0$ otherwise. For $D\subseteq[k]$ put

$$
V_D=\operatorname{span}_{\mathbb R}\{(S_c)_{\sigma,\cdot}:c\in D,\ \sigma\in\Sigma\}\subseteq\mathbb R^d.
$$

For neighbours $a,b$, **global observability** means $\ell_a-\ell_b\in V_{[k]}$ and **local observability** means $\ell_a-\ell_b\in V_{N_{ab}}$. The game satisfies the respective condition when every neighbouring pair does, including vacuously when there are no such pairs.

## Depends on

- [Minimax regret in a finite partial-monitoring game](partial-monitoring-minimax-regret.md)
- [Cells and neighbours in partial monitoring](partial-monitoring-cells-and-neighbours.md)
- [Span of a set of vectors](../../../../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

None.

## Sources

- T. Lattimore and C. Szepesvári, [*Bandit Algorithms*][lattimore2020banditonline], Cambridge University Press (2020), authors’ free online edition (PDF dated 12 August 2024), §37.2.2, p. 486, equation (37.3) and the definitions following it (quantification over neighbours); §37.4, proof of Theorem 37.12, Step 1, pp. 489–490, and proof sketch of Theorem 37.13, p. 492 (local and global row spaces).
- T. Lattimore and C. Szepesvári, [*Cleaning up the neighborhood: A full classification for adversarial partial monitoring*][lattimore2019cleaning], ALT 2019, PMLR 98, Appendix C, proof of Theorem 13, Step 1, PDF pp. 20–21 (one row per signal of the common alphabet).
- G. Bartók, D. Foster, D. Pál, A. Rakhlin and C. Szepesvári, [*Partial monitoring: classification, regret bounds, and algorithms*][bartok2014partialmonitoringms], authors’ manuscript of 16 May 2014, §2, Definitions 4 and 6, p. 5 (signal matrices indexed by symbols used in each row and the local span condition).

[bartok2014partialmonitoringms]: https://sites.ualberta.ca/~szepesva/papers/partial_monitoring-mor.pdf
[lattimore2019cleaning]: https://proceedings.mlr.press/v98/lattimore19a/lattimore19a.pdf
[lattimore2020banditonline]: https://tor-lattimore.com/downloads/book/book.pdf
