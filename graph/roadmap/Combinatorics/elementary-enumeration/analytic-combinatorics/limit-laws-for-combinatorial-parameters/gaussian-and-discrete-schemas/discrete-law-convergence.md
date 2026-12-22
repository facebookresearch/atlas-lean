# Convergence of laws on the nonnegative integers

Take laws $p_n,q$ on $\mathbb Z_{\ge0}$, each of total mass one, and set $F_n(k)=\sum_{j=0}^k p_n(j)$ and $G(k)=\sum_{j=0}^k q(j)$. These three convergence criteria are equivalent:

- $F_n(k)\to G(k)$ for each $k\ge0$;
- $p_n(k)\to q(k)$ for each $k\ge0$;
- $d_{\mathrm{TV}}(p_n,q)\to0$, where $d_{\mathrm{TV}}(p_n,q)=\tfrac12\sum_{k\ge0}|p_n(k)-q(k)|$.

Under these criteria, the CDF errors and the mass-function errors both tend to zero uniformly in the integer $k$.

## Depends on

- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Scheffé's lemma](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/scheff-s-lemma/scheffe-lemma.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.2.1, Definition IX.1 and Eqs. (5)–(7), pp. 621–622; Notes IX.2 and IX.4, p. 623](https://ac.cs.princeton.edu/home/AC.pdf).
