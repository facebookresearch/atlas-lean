# Loss of support at the lower endpoint of the linear model

Let $P_0$ be a no-linkage probability mass function on a finite set $V$ of inheritance
vectors. Write $H=\{v\in V:P_0(v)>0\}$. Let the allele-sharing score $Z:V\to\mathbb R$
have mean zero and variance one under $P_0$. For real $\delta$ put
$P_\delta(v)=P_0(v)(1+\delta Z(v))$.

The extremes $m=\min_{v\in H} Z(v)$ and $M=\max_{v\in H} Z(v)$ satisfy $m<0<M$.
For $\delta\le 0$ the smallest linear factor on $H$ is

$$\min_{v\in H}(1+\delta Z(v))=1+\delta M.$$

In particular, the factor is nonnegative throughout $H$ for $-1/M\le\delta\le 0$.
The mass is zero off $H$, and its signs on $H$ obey the following boundary conditions:

- For $-1/M<\delta\le 0$, every vector in $H$ retains positive mass.
- At $\delta=-1/M$, the vectors in $H$ that lose all their mass are exactly those with
  $Z(v)=M$. All other vectors in $H$ retain positive mass.
- For $\delta<-1/M$, every vector in $H$ with $Z(v)=M$ has strictly negative mass.

## Depends on

- [Inheritance Vector](../inheritance-vector.md)
- [Null Mean](null-mean.md)
- [Null Variance](null-variance.md)
- [Normalized Score](normalized-score.md)
- [Linear Model](linear-model.md)

## Proof depends on

- [Linear model from the null moments](linear-model-eq-of-mean-variance.md)
- [The bound on `δ` is sharp](linear-model-neg-of-gt.md)

## Expansion

Separate the strict signs of the two score extremes from the minimum-factor identity and the
classification of all zero masses at the endpoint, allowing ties and zero null masses.

## Sources

- L. Ängquist, [*A Unified Discussion on the Concept of Score Functions Used in the Context of Nonparametric Linkage Analysis*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2735957/), Bioinformatics and Biology Insights 2 (2008), 119–132, §1.1, (1)–(2), and §2.4, (11) and the following display, for inheritance vectors and standardization under a uniform null.
- The [linear model](linear-model.md) supplies the mass formula with weight one. The support and sign results for arbitrary finite null laws are derived here.
