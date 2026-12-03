# Friends, enemies and frenemies

In a [production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md), let $\pi_i(M_1, \dots, M_N)$ be the profit of a firm of industry $i$ as a function of the masses of firms, holding the other masses fixed (out of equilibrium). Industry $j$ is an *enemy* of industry $i$ if $\partial\pi_i/\partial M_j < 0$ everywhere, a *friend* if $\partial\pi_i/\partial M_j > 0$ everywhere, and a *frenemy* if $\partial\pi_i/\partial M_j$ takes both signs.

**Theorem.**

1. Let $\sigma > 1$. If $\Omega$ is diagonal, every industry is an enemy of every other. If $\Omega$ is not diagonal, industries can be frenemies.
2. Let $M(\Delta)$ be the equilibrium masses when firm-level masses come in discrete units of size $\Delta$, and $M(0)$ the masses of the continuous limit, which solve $\pi(M(0)) = 0$. With

    $$\|D\pi(\tilde M)\| = \sup\{\|D\pi(M)\| : M \in \operatorname{co}\{M(0), M(\Delta)\}\}, \qquad \|D\pi(\hat M)^{-1}\| = \sup\{\|D\pi(M)^{-1}\| : M \in \operatorname{co}\{M(0), M(\Delta)\}\},$$

    whenever these are finite,

    $$\|\pi(M(\Delta))\|\,\|D\pi(\tilde M)\|^{-1} \le \|M(\Delta) - M(0)\| \le \|\pi(M(\Delta))\|\,\|D\pi(\hat M)^{-1}\|.$$

## Depends on

- [Production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md)

## Proof depends on

- [Profits in terms of supplier and consumer centrality](profits-in-terms-of-supplier-and-consumer-centrality.md)
- [Entry shifts supplier and consumer centrality](entry-shifts-supplier-and-consumer-centrality.md)

## Proof sketch

A proof must:

- for part 1, differentiate $\pi_i$ through the profit formula and [entry shifts supplier and consumer centrality](entry-shifts-supplier-and-consumer-centrality.md). With $\Omega$ diagonal, only the aggregate-demand term depends on $M_j$, and its sign for $\sigma > 1$ makes $j$ an enemy. With off-diagonal links, the centrality terms can have the other sign. "Can be frenemies" needs an explicit example;
- for part 2, apply the mean value inequality to $\pi$ on the segment between $M(0)$ and $M(\Delta)$, using $\pi(M(0)) = 0$. The upper bound needs the invertibility of $D\pi$ along the segment, and the norms used must be stated.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Appendix E, Definition E.2, Proposition E.5 and Theorem E.6. Locators are to the working-paper version, whose numbering differs from the published article. Page 64.
