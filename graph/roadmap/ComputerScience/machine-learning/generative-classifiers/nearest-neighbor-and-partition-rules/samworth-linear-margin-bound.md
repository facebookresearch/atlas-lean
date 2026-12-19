# Samworth's linear margin bound

**Lemma (Samworth, Section 2, (2.1)).** Let $(X,Y)$ be a binary classification pair with $X\in\mathbb R^d$ and $Y\in\{1,2\}$. For a classification region $\mathcal R\subseteq\mathbb R^d$, write $\eta(x)=\mathbb P(Y=1\mid X=x)$. Assume Samworth's conditions (A.1)–(A.4) on the distribution and $\mathcal R$. Then there are constants $c,C,\varepsilon_0>0$ such that for every $0<\varepsilon<\varepsilon_0$,

$$
c\varepsilon\le\mathbb P\bigl(X\in\mathcal R,\ |\eta(X)-1/2|\le\varepsilon\bigr)\le C\varepsilon.
$$

## Depends on

- [Samworth's regularity conditions for nearest neighbour regret](samworth-nearest-neighbour-regularity-conditions.md)

## Sources

- R. J. Samworth, *Optimal weighted nearest neighbour classifiers*, Annals of Statistics 40(5) (2012), Section 2, equation (2.1), p. 2739. <https://doi.org/10.1214/12-AOS1049>
