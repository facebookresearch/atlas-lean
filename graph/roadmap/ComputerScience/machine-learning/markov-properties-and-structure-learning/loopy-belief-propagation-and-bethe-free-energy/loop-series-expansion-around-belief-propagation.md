# Chertkov-Chernyak loop series: the partition function as the Bethe value times a sum over generalized loops

At any fixed point of loopy belief propagation on a binary model, the exact partition function equals the belief-specific Bethe value times one plus a finite sum of explicit loop corrections built from central moments of the beliefs.

**Theorem (loop series).** Let $p(x)\propto\prod_{a}f_a(x_a)$ be a factor graph with binary variables $x_i\in\{-1,1\}$ and strictly positive factors, and let $b=(b_i,b_a)$ be the beliefs of a fixed point of loopy belief propagation with positive messages, with Bethe value $Z_{\mathrm{Bethe}}(b)=\exp(-F_{\mathrm{Bethe}}(b))$ at that fixed point. Write $m_i=\mathbb E_{b_i}[x_i]$, so $|m_i|<1$. A generalized loop $C$ is a nonempty set of edges of the factor graph such that every variable and factor node incident to $C$ has degree at least $2$ in $C$; let $d_i(C)$ and $a\cap C$ denote the degree of variable $i$ and the set of variables of factor $a$ joined to $a$ by edges of $C$. Then

$$
Z=Z_{\mathrm{Bethe}}(b)\Big(1+\sum_{C}r_C\Big),\qquad r_C=\prod_{a\in C}\mu_{a;C}\prod_{i\in C}\frac{\mathbb E_{b_i}\big[(x_i-m_i)^{d_i(C)}\big]}{(1-m_i^2)^{d_i(C)}},
$$

where $\mu_{a;C}=\mathbb E_{b_a}\big[\prod_{i\in a\cap C}(x_i-m_i)\big]$ is the joint central moment of the factor belief over the loop edges at $a$, and the sum runs over all generalized loops. On a tree there is no generalized loop and $Z=Z_{\mathrm{Bethe}}(b)$.

## Expansion

Each factor is rewritten through the gauge given by the fixed-point messages as its belief divided by the product of its single-variable beliefs, then each variable function is expanded in the orthogonal basis $\{1,x_i-m_i\}$ normalized by $1-m_i^2$; terms with a vertex of degree one vanish by the fixed-point equations, leaving exactly generalized loops. The Bethe value here is that of the given fixed point, not an optimized one. A good expansion adds pages for generalized loops, the gauge transformation of factors by messages, and the orthogonal expansion of binary functions.

## Depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)

## Proof depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Loopy belief propagation fixed points are stationary points of the Bethe free energy](bp-fixed-points-are-bethe-stationary-points.md)

## Sources

- M. Chertkov, V. Y. Chernyak, *Loop calculus in statistical physics and information science*, Physical Review E 73:065102(R), 2006. Main formula (loop series) and its derivation. <https://doi.org/10.1103/PhysRevE.73.065102>
