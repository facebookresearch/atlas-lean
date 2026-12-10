# A firm's profit increases with its worker's type

In the [assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md), assume that $x_{m,n}$ is strictly increasing in the worker's type $m \in \{0, 1, \dots, M\}$ for every firm type $n$, that is $0 = x_{0,n} < x_{1,n} < \cdots < x_{M,n}$. Let $q$ be the queues of a competitive search equilibrium, fix a firm type $n$, and for every $m$ with $q_{m,n} > 0$ let $w_{m,n}$ be the wage of [the decentralization result](competitive-search-equilibrium-decentralizes-the-social-optimum.md). If $m_1 < m_2$, $q_{m_1,n} > 0$ and $q_{m_2,n} > 0$, then

$$x_{m_2,n} - w_{m_2,n} > x_{m_1,n} - w_{m_1,n}.$$

So in a competitive search equilibrium a firm's ex post profit is strictly larger when it hires a more productive worker among the types that apply to it.

## Depends on

- [Assignment economy with coordination frictions](../assignment-with-coordination-frictions/assignment-economy-with-coordination-frictions.md)
- [A competitive search equilibrium decentralizes the social optimum](competitive-search-equilibrium-decentralizes-the-social-optimum.md)

## Proof depends on

The proof uses only algebra and the inequality $e^t > 1 + t$ for real $t \ne 0$; it cites no outside theorem. Summation by parts, with $e^{-(Q_{m'+1,n} - Q_{m,n})}(1 - e^{-q_{m',n}}) = a_{m'+1} - a_{m'}$ for $a_{m'} = e^{-(Q_{m',n} - Q_{m,n})}$ and $x_{0,n} = 0$, writes the bracket of the wage as $\sum_{m' \le m} a_{m'} (x_{m',n} - x_{m'-1,n})$, a sum of nonnegative terms with a positive first term. First take $m_1 < m_2$ with $q_{m,n} = 0$ for every $m$ strictly between them. For $q > 0$, $e^q > 1 + q$ gives $q/(1 - e^{-q}) > 1$ and $q e^{-q}/(1 - e^{-q}) < 1$. Hence $w_{m_1,n}$ exceeds the sum over $m' \le m_1$ of $e^{-(Q_{m',n} - Q_{m_1+1,n})}(x_{m',n} - x_{m'-1,n})$, and $w_{m_2,n}$ is below the sum over $m' \le m_2$ of $e^{-(Q_{m',n} - Q_{m_2,n})}(x_{m',n} - x_{m'-1,n})$. Since $Q_{m,n} = Q_{m_2,n}$ for $m_1 < m \le m_2$, the terms with $m' \le m_1$ cancel in the difference, and the rest sum to $x_{m_2,n} - x_{m_1,n}$, so $w_{m_2,n} - w_{m_1,n} < x_{m_2,n} - x_{m_1,n}$. For general $m_1 < m_2$, chain this over the consecutive types with positive queues between them.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Proposition 4 in Section V and its proof in the Appendix (the regrouped wage (A1)).
