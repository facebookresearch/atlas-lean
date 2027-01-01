# The first universal level of the analytical hierarchy

**Definition.** A set $A\subseteq\mathbb N$ belongs to the lightface class $\Pi^1_1$ if there is an arithmetical formula $\theta(n,f)$ with no free parameters other than the natural number $n$ and the function $f$ such that, for every $n\in\mathbb N$,

$$
n\in A\quad\Longleftrightarrow\quad\forall f:\mathbb N\to\mathbb N,\ \theta(n,f).
$$

Here arithmetical means that the quantifiers inside $\theta$ range only over natural numbers; the formula may use the values of $f$ at natural-number arguments. The outer quantifier ranges over all total functions, not just computable ones. The class $\Sigma^1_1$ consists of the complements of $\Pi^1_1$ sets, equivalently the sets defined by the same form with an existential function quantifier.

A set $B\subseteq\mathbb N$ is $\Pi^1_1$-hard under computable many-one reductions if for every $A\in\Pi^1_1$ there is a total computable $g:\mathbb N\to\mathbb N$ such that $n\in A$ if and only if $g(n)\in B$ for all $n\in\mathbb N$. It is $\Pi^1_1$-complete if it is both hard in this sense and belongs to $\Pi^1_1$. For effectively coded inputs, apply these definitions to the set of codes.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque, and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), Article 109 (PODS 2025), <https://doi.org/10.1145/3725246>. See [Section 2, “Computability Theory,” p. 4, and Appendix A.1, pp. 17–19](https://arxiv.org/pdf/2505.16551v1), for the first analytical level and the effective reductions used for completeness.
