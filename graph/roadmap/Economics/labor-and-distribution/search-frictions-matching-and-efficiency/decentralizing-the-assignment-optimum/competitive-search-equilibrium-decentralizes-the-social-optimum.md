# A competitive search equilibrium decentralizes the social optimum

In the [competitive search equilibrium of the assignment economy](competitive-search-equilibrium-of-the-assignment-economy.md), assume that $x_{m,n}$ is strictly increasing in the worker's type $m \in \{0, 1, \dots, M\}$ for every firm type $n$, that is $0 = x_{0,n} < x_{1,n} < \cdots < x_{M,n}$. For an array $q = (q_{m,n})$ and a pair with $q_{m,n} > 0$ define the wage

$$ w_{m,n} = \frac{q_{m,n} e^{-q_{m,n}}}{1 - e^{-q_{m,n}}} \Bigl[ x_{m,n} - \sum_{m'=1}^{m-1} e^{-(Q_{m'+1,n} - Q_{m,n})} \bigl(1 - e^{-q_{m',n}}\bigr) x_{m',n} \Bigr]. $$

Then:

1. In every competitive search equilibrium there is an array $q^*$ with $q_{m,(n,j)} = q^*_{m,n}$ for every firm $(n, j)$ and every $m$; $q^*$ is the unique social optimum; $q^*$ and the expected incomes $v$ satisfy the complementary slackness conditions; and $w_{m,(n,j)}$ equals the wage above for $q^*$ whenever $q^*_{m,n} > 0$.
2. The expected incomes are the same in every competitive search equilibrium: $v_m$ equals the marginal product of a type-$m$ application at any firm type $n$ with $q^*_{m,n} > 0$, and such an $n$ exists because $\mu_m > 0$.
3. Conversely, let $q^*$ be a social optimum and let $v$ satisfy the complementary slackness conditions with $q^*$. Give every type-$n$ firm the queues $q^*_{\cdot,n}$, the wage above when $q^*_{m,n} > 0$, and any wage $w_{m,(n,j)} \le v_m e^{Q^*_{m+1,n}}$ when $q^*_{m,n} = 0$. This is a competitive search equilibrium.

Wages at pairs with $q^*_{m,n} = 0$ are restricted only by the inequality in part 3.

## Depends on

- [Competitive search equilibrium of the assignment economy](competitive-search-equilibrium-of-the-assignment-economy.md)
- [The complementary slackness conditions characterize the social optimum, which is unique](../assignment-with-coordination-frictions/complementary-slackness-characterizes-the-unique-social-optimum.md)

## Proof depends on

- [A firm's problem reduces to choosing queues](firm-problem-reduces-to-choosing-queues.md): given $v$, every type-$n$ firm maximizes the same strictly concave function, whose maximizer is unique, so all type-$n$ firms choose one column $q^*_{\cdot,n}$, and that column satisfies the complementary slackness conditions for column $n$. The resource constraint then reads $\sum_n \nu_n q^*_{m,n} = \mu_m$, so $q^*$ is feasible. The wage follows from the queue rule and the equality case of the conditions, because $e^{Q_{m+1,n} - Q_{m,n}} = e^{-q_{m,n}}$. Part 3 runs the same steps backwards, the inequality for $q^*_{m,n} = 0$ being the queue rule's zero case.
- [The complementary slackness conditions characterize the social optimum, which is unique](../assignment-with-coordination-frictions/complementary-slackness-characterizes-the-unique-social-optimum.md): makes $q^*$ in part 1 a social optimum and gives its uniqueness.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): Section IV.B and Proposition 2, proved in the text before the proposition, with the wage equation (13). The source notes that the wage is not determined where the queue is zero.
