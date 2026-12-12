# Profit-maximizing pooling weights of a pair have a fixed ratio

In the setting of [the concave program over pooling weights](generic-optimal-disclosure-solves-a-concave-program.md), let $\beta$ and $\beta'$ maximize $F$ on $B$ and let $\{i, j\} \in U$ with $\beta_{ij}, \beta_{ji}, \beta'_{ij}, \beta'_{ji} > 0$. Then the signals that pool $i$ and $j$ in the two corresponding disclosure rules have the same posterior payoffs, and $\beta_{ij}/\beta_{ji} = \beta'_{ij}/\beta'_{ji}$.

## Proof sketch

By that program's parts 2 and 3, the rules built from $\beta$ and $\beta'$ are profit-maximizing. The posterior payoffs of the signal pooling $i$ and $j$ are $(\beta_{ij} x_i + \beta_{ji} x_j)/(\beta_{ij} + \beta_{ji})$ and the same with $\beta'$, where $x_k = (\pi_k, v_k)$. By genericity $Z_{ij} < 0$, so both points lie on a line of strictly negative slope, where two distinct points are strictly unordered. By [the ordering of signals across profit-maximizing rules](signals-of-two-profit-maximizing-rules-are-ordered.md) they coincide, and since $x_i \ne x_j$ the weight on $x_i$, and hence the ratio, is the same.

## Depends on

- [Generic optimal disclosure solves a concave program over pooling weights](generic-optimal-disclosure-solves-a-concave-program.md)

## Proof depends on

- [Generic optimal disclosure solves a concave program over pooling weights](generic-optimal-disclosure-solves-a-concave-program.md)
- [Signals of two profit-maximizing rules are ordered](signals-of-two-profit-maximizing-rules-are-ordered.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Appendix A, Corollary 1 and its proof, stated there for solutions of program (6). Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
