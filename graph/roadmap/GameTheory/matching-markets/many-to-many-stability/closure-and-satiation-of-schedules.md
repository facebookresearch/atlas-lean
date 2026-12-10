# Closure and satiation of schedules

Let $C$ be a consistent, persistent and continuous [schedule choice function](schedule-choice-functions-and-revealed-preference.md) whose domain $B$ is either all of $\bar B = \{x \in \mathbb{R}^n_{\ge 0} : x \le b\}$ or, for an integer bound $b$, the integer points of $\bar B$. Write $b_i$ for the vector with $i$-th entry $b(i)$ and all other entries $0$.

- The *closure* of an acceptable schedule $x$ is $\bar x = \sup\{y \in B : C(y) = x\}$, the componentwise supremum.
- An acceptable schedule $x$ is *$i$-satiated* if $C_i(y) \le x(i)$ for every $y \in B$ with $y \ge x$: the agent would not take more of item $i$ if it were offered with no other item reduced.

The source states its results for these two domains and assumes continuity from Section 2.1 on; on the integer points every choice function is continuous.

## Depends on

- [Schedule choice functions and revealed preference](schedule-choice-functions-and-revealed-preference.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Sections 2.1 and 2.2, the closure and satiation; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
