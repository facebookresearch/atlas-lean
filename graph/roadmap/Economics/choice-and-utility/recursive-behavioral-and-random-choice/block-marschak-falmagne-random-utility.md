# Block–Marschak–Falmagne random utility characterization

A random choice rule on a finite set of alternatives is a random utility rule if and only if all of its Block–Marschak polynomials are nonnegative.

**Setting.** Let $X$ be a finite nonempty set, $\mathcal{M}$ its set of nonempty menus, and let random choice rules, random utility rules and the Block–Marschak polynomials $q(x, A)$ be as defined for random utility.

**Theorem (Block–Marschak 1960; Falmagne 1978).** A random choice rule $p$ on $X$ is a random utility rule if and only if

$$q(x, A) = \sum_{B \in \mathcal{M},\ A \subseteq B} (-1)^{\lvert B \setminus A \rvert}\, p(x, B) \ge 0 \quad \text{for every } A \in \mathcal{M} \text{ and every } x \in A.$$

Block and Marschak proved that the conditions are necessary and sufficient when $X$ has at most three alternatives and that they are necessary in general; Falmagne proved sufficiency for every finite $X$. The distribution $\pi$ on rankings is not unique in general.

## Depends on

- [Block–Marschak polynomials and random utility](block-marschak-polynomials-and-random-utility.md)

## Proof depends on

- [Block–Marschak polynomials and random utility](block-marschak-polynomials-and-random-utility.md)

## Expansion

- Necessity: by Möbius inversion, $q(x, A)$ is the probability that the alternatives ranked above $x$ are exactly $X \setminus A$, hence nonnegative.
- Flow identities: show that for every menu $A \ne X$ the numbers $q(x, A)$ satisfy $\sum_{x \in A} q(x, A) = \sum_{y \in X \setminus A} q(y, A \cup \{y\})$, so that they define a nonnegative unit flow from $X$ to $\emptyset$ on the lattice of subsets of $X$ ordered by removing one element.
- Sufficiency: decompose this flow into paths, each of which is a ranking of $X$, and check that the induced distribution on rankings reproduces $p$.

## Sources

- H. D. Block and J. Marschak, "Random orderings and stochastic theories of responses", in I. Olkin et al. (eds.), *Contributions to Probability and Statistics*, Stanford University Press, 1960, pp. 97–132.
- Jean-Claude Falmagne, "A representation theorem for finite random scale systems", *Journal of Mathematical Psychology* 18(1):52–72, 1978, [doi:10.1016/0022-2496(78)90048-2](https://doi.org/10.1016/0022-2496(78)90048-2).
