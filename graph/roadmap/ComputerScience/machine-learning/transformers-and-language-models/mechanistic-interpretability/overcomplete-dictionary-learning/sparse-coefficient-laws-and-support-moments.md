# Sparse coefficient laws and support moments for dictionary learning

Let $1\le k\le m$ be integers. A sparse code $X\in\mathbb R^m$ has random support $S=\{i:X_i\ne 0\}$ of size at most $k$. For a real dictionary $A$ with $m$ unit columns the noiseless observation is $Y=AX$.

In the class $\Gamma$ of Arora, Ge and Moitra, the activation probabilities $q_i=\Pr(i\in S)$ are of order $\Theta(k/m)$ uniformly in the coordinate: there are constants $0<c_1\le c_2$ such that $c_1k/m\le q_i\le c_2k/m$ for every $i\in\{1,\ldots,m\}$. Given $i\in S$, the value of $X_i$ has mean zero and satisfies $1\le |X_i|\le C$ almost surely, for a common constant $C\ge 1$. For every set $T\subseteq\{1,\ldots,m\}$ with $\Pr(T\subseteq S)>0$, the entries indexed by $T$ are independent under the law conditioned on $T\subseteq S$.

For a positive integer $\ell$, the additional **bounded $\ell$-wise moment** condition is that some constant $b>0$ satisfies

$$
\Pr(T\subseteq S)\le b^\ell\prod_{i\in T}q_i
\qquad (T\subseteq\{1,\ldots,m\},\ |T|=\ell).
$$

The constants $c_1$, $c_2$, $C$ and $b$ are fixed: they do not depend on the coordinate, on $m$ and $k$, or on the dimension of the observations. The support law need not be the uniform law on $k$-element sets.

## Depends on

- [Overcomplete sparse dictionary and sparse autoencoder model](../sparse-autoencoder-and-dictionary-model.md)
- [Conditional Probability](../../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/conditional-probability.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- S. Arora, R. Ge and A. Moitra, [*New Algorithms for Learning Incoherent and Overcomplete Dictionaries*](https://proceedings.mlr.press/v35/arora14.pdf), COLT 2014, PMLR 35, 779–806, §1 (sparsity), §1.2, Definition 2 and the following remarks (coefficient law and moments), and §1.3, notation (observations).
