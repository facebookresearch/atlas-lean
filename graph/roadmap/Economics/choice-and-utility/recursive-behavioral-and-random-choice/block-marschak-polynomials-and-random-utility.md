# Block–Marschak polynomials and random utility

A random choice rule assigns choice probabilities to every menu of a finite set, and it is a random utility rule when these probabilities come from a probability distribution over strict rankings.

**Setting.** Let $X$ be a finite nonempty set of alternatives and $\mathcal{M}$ the set of nonempty subsets (menus) of $X$.

**Definition (random choice rule).** A *random choice rule* is a function $p$ assigning to each menu $A \in \mathcal{M}$ and each $x \in A$ a number $p(x, A) \ge 0$ with $\sum_{x \in A} p(x, A) = 1$.

**Definition (random utility rule).** Let $L$ be the set of strict linear orders on $X$. A random choice rule $p$ is a *random utility rule* if there is a probability distribution $\pi$ on $L$ such that for every menu $A$ and every $x \in A$

$$p(x, A) = \pi\big(\{{\succ} \in L : x \succ y \text{ for all } y \in A \setminus \{x\}\}\big).$$

**Definition (Block–Marschak polynomials).** For a random choice rule $p$, a menu $A$ and $x \in A$, the *Block–Marschak polynomial* is

$$q(x, A) = \sum_{B \in \mathcal{M},\ A \subseteq B} (-1)^{\lvert B \setminus A \rvert}\, p(x, B).$$

If $p$ is a random utility rule with distribution $\pi$, Möbius inversion on the lattice of supersets of $A$ gives that $q(x, A)$ equals the $\pi$-probability that the set of alternatives ranked above $x$ is exactly $X \setminus A$.

## Depends on

- [Rational preference relation](../preference-relations-and-choice/preference.md)

## Sources

- H. D. Block and J. Marschak, "Random orderings and stochastic theories of responses", in I. Olkin et al. (eds.), *Contributions to Probability and Statistics*, Stanford University Press, 1960, pp. 97–132.
- Jean-Claude Falmagne, "A representation theorem for finite random scale systems", *Journal of Mathematical Psychology* 18(1):52–72, 1978, [doi:10.1016/0022-2496(78)90048-2](https://doi.org/10.1016/0022-2496(78)90048-2).
