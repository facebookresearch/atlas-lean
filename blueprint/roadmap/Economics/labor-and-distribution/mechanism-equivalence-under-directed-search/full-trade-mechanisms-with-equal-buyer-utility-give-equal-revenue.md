
# Full-trade mechanisms that give buyers the same utility give the seller the same revenue

With a [meeting technology and full-trade mechanisms](meeting-technology-and-full-trade-mechanisms.md), fix a buyer–seller ratio $\lambda > 0$. For every full-trade mechanism $m$,

$$\Pi(m, \lambda) = 1 - P_0(\lambda) - \lambda\, U(m, \lambda).$$

Consequently, any two full-trade mechanisms $m$ and $m'$ with $U(m', \lambda) = U(m, \lambda)$ give the seller the same expected payoff, $\Pi(m', \lambda) = \Pi(m, \lambda)$.

So under directed search, where competition pins down the utility a seller must offer buyers, every full-trade mechanism, whether a posted price or an auction, yields the same revenue: the seller keeps the expected surplus from trading minus what buyers must be promised.

## Depends on

- [Meeting technologies and full-trade selling mechanisms](meeting-technology-and-full-trade-mechanisms.md)

## Proof depends on

- [Meeting technologies and full-trade selling mechanisms](meeting-technology-and-full-trade-mechanisms.md)

The proof is a direct computation: full trade gives $\pi^m_n = 1 - n u^m_n$, the probabilities $P_n$ sum to one, and the consistency condition $n P_n(\lambda) = \lambda Q_n(\lambda)$ turns $\sum_n P_n(\lambda)\, n u^m_n$ into $\lambda U(m, \lambda)$; it uses no outside theorem.

## Sources
- J. Eeckhout and P. Kircher, "Sorting versus screening: search frictions and competing mechanisms", *Journal of Economic Theory* 145(4):1354–1385, 2010, <https://doi.org/10.1016/j.jet.2010.01.005>: Proposition 1 (equivalence result) and its proof in Section 2.2.
