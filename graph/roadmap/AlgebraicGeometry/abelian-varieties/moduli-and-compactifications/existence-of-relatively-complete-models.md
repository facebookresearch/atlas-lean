# Relatively complete models exist after scaling the polarization

Let $\tilde G$ be a split torus over $S$ with character group $X$, $Y \subset \tilde G(K)$ a [set of periods](periods-and-polarizations-of-a-split-torus.md) and $\phi$ a [polarization](periods-and-polarizations-of-a-split-torus.md) of $Y$, where $A$, $I$ and $S$ are as in that definition. Then for every sufficiently large integer $n$ there is a [relatively complete model](relatively-complete-model-of-a-split-torus.md) of $\tilde G$ with respect to $Y$ and the polarization $2n\phi$.

## Depends on

- [Periods and polarizations of a split torus](periods-and-polarizations-of-a-split-torus.md)
- [Relatively complete model of a split torus](relatively-complete-model-of-a-split-torus.md)

## Proof depends on

None.

## Expansion

- Define stars in a character group (Mumford, Definition 2.2).
- Define the graded $A$-algebra $R_{\phi,\Sigma}$ of a polarization $\phi$ and a star $\Sigma$ (Mumford, Definition 2.3).
- Prove that for every $\alpha \in X$ there is $n \ge 1$ with $\mathcal X^{n\phi(y)+\alpha}(y) \in A$ for all $y \in Y$ (Mumford, Lemma 1.4).
- Prove that if a positive integer $n_y$ is given for every $y \in Y \setminus \{0\}$, then there are $y_1, \ldots, y_k \in Y \setminus \{0\}$ and a finite subset $F \subset Y$ such that for every $z \in Y \setminus F$ some $i$ has $\mathcal X^{\phi(z)}(y_i) \in [\mathcal X^{\phi(y_i)}(y_i)]^{n_{y_i}} A$ (Mumford, Lemma 1.3).
- Prove that the basic affine open subsets of $\operatorname{Proj} R_{\phi,\Sigma}$ are of finite type over $A$ (Mumford, Proposition 2.4).

## Sources

- D. Mumford, "An analytic construction of degenerating abelian varieties over complete rings", *Compositio Math.* 24 (1972), 239–272, <http://www.numdam.org/item?id=CM_1972__24_3_239_0>: Lemmas 1.3 and 1.4, Definitions 2.2 and 2.3, Proposition 2.4, and Theorem 2.5 with the argument before it.
