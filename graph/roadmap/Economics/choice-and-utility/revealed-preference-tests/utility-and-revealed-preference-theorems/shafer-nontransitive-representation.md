# Shafer: nontransitive preferences have skew-symmetric representations

Shafer showed that complete continuous preferences need not be transitive to be represented numerically: a continuous skew-symmetric function of pairs records which bundle is preferred.

**Setting.** Let $X \subseteq \mathbb{R}^L$ be a consumption set and $\succsim$ a complete relation on $X$ that is continuous, meaning $\succsim$ is a closed subset of $X \times X$ and its strict part $\succ$ is open. Transitivity is not assumed.

**Theorem (Shafer 1974).** There is a continuous $k \colon X \times X \to \mathbb{R}$ with $k(y,x) = -k(x,y)$ for all $x, y$ such that

$$
x \succsim y \iff k(x,y) \ge 0.
$$

**Remarks.** If $\succsim$ is also transitive with continuous utility $u$, one may take $k(x,y) = u(x) - u(y)$. Shafer used such representations, together with convexity assumptions on the preferences, to prove existence of demand without transitivity.

## Depends on

None.

## Proof depends on

None.

## Expansion

- The sets $\{(x,y) : x \succ y\}$ and $\{(x,y) : y \succ x\}$ are disjoint open subsets of the metric space $X \times X$.
- Let $d_+$ and $d_-$ be the distances to their complements and set $k(x,y) = d_+(x,y) - d_-(x,y)$, which is continuous.
- Swapping coordinates exchanges the two sets, so $k$ is skew-symmetric, and $k \ge 0$ exactly off the set where $y \succ x$, which by completeness is where $x \succsim y$.

## Sources

- [Shafer, W. J. (1974). The nontransitive consumer. Econometrica 42, 913.](https://doi.org/10.2307/1913797)
