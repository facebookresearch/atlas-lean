# Effective continuity by rational interval enclosures

A function $f:\mathbb R^n\to\mathbb R$ is *effectively continuous* if there is a computable map taking each tuple of nonempty open intervals $(a_i,b_i)$ with rational endpoints to an open interval $(c,d)$ with rational endpoints, with the following properties:

1. For every $x\in\prod_{i=1}^n(a_i,b_i)$, one has $c<f(x)<d$.
2. For every real $M>0$ and $\varepsilon>0$ there is a real $\delta>0$ such that $d-c<\varepsilon$ whenever every $(a_i,b_i)$ lies in $[-M,M]$ and every $b_i-a_i<\delta$.

The same map must work for all input boxes. The paper denotes the class of these functions by $\mathrm{ECF}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Hankala, M. Hannula, J. Kontinen and J. Virtema, [Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions](https://ojs.aaai.org/index.php/AAAI/article/download/29118/30114), AAAI 2024, pp. 12279–12280, Definition 1, after T. Servi, *On the First-Order Theory of Real Exponentiation*, Definition 4.2.1.
