# Valiant evolvability: monotone conjunctions are evolvable

Valiant introduced evolvability as a restricted form of learning by mutation and selection, showed that monotone conjunctions are evolvable over the uniform distribution, and that evolvable classes are learnable from statistical queries.

**Theorem (Valiant, 2009).** Fix $n$ and the uniform distribution $U$ on $\{0,1\}^n$, and let functions take values in $\{-1, 1\}$. For a representation $r$ (a polynomial-size circuit computing $r : \{0,1\}^n \to \{-1,1\}$) and target $f$, the performance is $\mathrm{Perf}_f(r) = \mathbb{E}_{x \sim U}[r(x)f(x)]$. An evolution algorithm consists of a polynomial-time randomized mutator that, given $r$, outputs a polynomial-size set of neighbours with probabilities, a tolerance $t(n, 1/\varepsilon) \ge 1/\mathrm{poly}(n, 1/\varepsilon)$, and a sample size $s(n, 1/\varepsilon) \le \mathrm{poly}(n, 1/\varepsilon)$ used to estimate performances empirically; in each generation, a neighbour whose estimated performance exceeds that of $r$ by more than $t$ is selected if one exists (chosen with probability proportional to the mutator's probabilities among the beneficial ones), and otherwise a neutral neighbour (estimated performance within $t$) is selected. A class $C$ is evolvable over $U$ if there is such an algorithm that, for every $f \in C$, every starting representation and every $\varepsilon > 0$, reaches with probability at least $1 - \varepsilon$ a representation $r$ with $\mathrm{Perf}_f(r) \ge 1 - \varepsilon$ within $\mathrm{poly}(n, 1/\varepsilon)$ generations. Then: (1) monotone conjunctions over $x_1, \ldots, x_n$ are evolvable over $U$; (2) every class evolvable over a distribution $D$ is learnable from statistical queries over $D$; consequently (3) the class of parity functions is not evolvable over $U$.

## Expansion

For (1), the representations are monotone conjunctions with at most $O(\log(1/\varepsilon))$ literals together with a special handling of long targets; the mutator adds, deletes or swaps one variable. Valiant shows that, for a target conjunction, from any current conjunction some single mutation increases the performance by an inverse-polynomial amount unless the performance is already at least $1 - \varepsilon$, and that neutral or deleterious mutations cannot occur in a way that stalls progress for too long. For (2), an evolution algorithm can be simulated by a statistical-query learner: each generation only needs estimates of $\mathbb{E}[r'(x)f(x)]$ for polynomially many neighbours $r'$, which are correlational statistical queries of inverse-polynomial tolerance. (3) follows from (2) and the theorem that parities over $\{0,1\}^n$ are not learnable from polynomially many statistical queries of inverse-polynomial tolerance under the uniform distribution.

Key unstated prerequisites needed before this node is ready for formalization:

- Valiant's evolvability model: representations, mutators, tolerance, selection rules and performance.
- Simulation of an evolution algorithm by correlational statistical queries.
- The statistical-query lower bound for parity functions under the uniform distribution.

## Depends on

- [Statistical query model with tolerance and the SQ dimension](../statistical-query-dimension/statistical-query-dimension.md)

## Proof depends on

- [Statistical query model with tolerance and the SQ dimension](../statistical-query-dimension/statistical-query-dimension.md)
- [Parities are not learnable from statistical queries](../statistical-query-dimension/parities-not-sq-learnable.md)

## Sources

- L. G. Valiant, "Evolvability", Journal of the ACM 56(1) (2009), Article 3, [doi:10.1145/1462153.1462156](https://doi.org/10.1145/1462153.1462156) (definition of evolvability, evolvability of monotone conjunctions over the uniform distribution, and the inclusion in statistical-query learnability).
