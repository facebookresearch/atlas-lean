# De Pril recursion for the individual life model

For a portfolio of independent life policies with integer benefits, the exact distribution of aggregate claims follows from a recursion whose coefficients are power sums of the odds of death.

**Setting.** A portfolio has $n_{ij}\ge 0$ independent policies with benefit $i\in\{1,\dots,a\}$ (in integer monetary units) and probability of claim $q_j\in(0,1)$, $j=1,\dots,b$; each policy pays its benefit with probability $q_j$ and nothing otherwise. Let $S$ be the aggregate claim and $p(s)=P(S=s)$.

**Theorem (De Pril 1986).** $p(0)=\prod_{i=1}^a\prod_{j=1}^b(1-q_j)^{n_{ij}}$, and for $s\ge 1$

$$
p(s)=\frac{1}{s}\sum_{i=1}^{\min(a,s)}\ \sum_{k=1}^{\lfloor s/i\rfloor}h(i,k)\,p(s-ik),\qquad h(i,k)=i\,(-1)^{k-1}\sum_{j=1}^b n_{ij}\Big(\frac{q_j}{1-q_j}\Big)^k.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- [N. De Pril, On the Exact Computation of the Aggregate Claims Distribution in the Individual Life Model, ASTIN Bulletin 16 (1986) 109–112](https://doi.org/10.2143/ast.16.2.2015003)
