# Block–Marschak polynomials and random utility

A random choice rule assigns choice probabilities to every menu of a finite set, and it is a random utility rule when these probabilities come from a probability distribution over strict rankings.

**Setting.** Let $X$ be a finite nonempty set of alternatives and $\mathcal{M}$ the set of nonempty subsets (menus) of $X$.

**Definition (random choice rule).** A *random choice rule* is a function $p$ assigning to each menu $A \in \mathcal{M}$ and each $x \in A$ a number $p(x, A) \ge 0$ with $\sum_{x \in A} p(x, A) = 1$.

**Definition (random utility rule).** Let $L$ be the set of strict linear orders on $X$. A random choice rule $p$ is a *random utility rule* if there is a probability distribution $\pi$ on $L$ such that for every menu $A$ and every $x \in A$

$$p(x, A) = \pi\big(\{{\succ} \in L : x \succ y \text{ for all } y \in A \setminus \{x\}\}\big).$$

**Definition (Block–Marschak polynomials).** For a random choice rule $p$, a menu $A$ and $x \in A$, the *Block–Marschak polynomial* is

$$q(x, A) = \sum_{B \in \mathcal{M},\ A \subseteq B} (-1)^{\lvert B \setminus A \rvert}\, p(x, B).$$

## Sources

- H. D. Block and J. Marschak, *Random orderings and stochastic theories of responses*, in I. Olkin et al. (eds.), *Contributions to Probability and Statistics*, Stanford University Press, 1960, pp. 97–132 (random orderings and the polynomials $q(x, A)$) (not read; unverified).
- Jean-Claude Falmagne, *A representation theorem for finite random scale systems*, *Journal of Mathematical Psychology* 18(1):52–72, 1978, [doi:10.1016/0022-2496(78)90048-2](https://doi.org/10.1016/0022-2496(78)90048-2) (random scale systems on a finite set and the polynomials $q(x, A)$) (not read; unverified).
- Daniel L. McFadden, *Revealed stochastic preference: a synthesis*, working paper, University of California, Berkeley, 2003; published in *Economic Theory*, 2005, [doi:10.1007/s00199-004-0495-3](https://doi.org/10.1007/s00199-004-0495-3), Section 3.2 (Definitions 3.2.1–3.2.2: menus forming a net and the Block–Marschak polynomials) and Theorem 3.3 (random utility rules as distributions over strict rankings).
