# Q-form Bellman operator of a policy

Let $S$ carry a σ-algebra in which
singletons are measurable, let $r : S \times A \to \mathbb{R}$ be a reward, let $P$ assign to
each pair $(x, a)$ a probability mass function $P(\cdot \mid x, a)$ on $S$, and let
$\pi : S \to A$ be a policy. The Bellman operator of $\pi$ sends a function
$Q : S \times A \to \mathbb{R}$ to the function

$$
(\mathbb{T}^\pi Q)(x, a) = r(x, a) + \mathbb{E}_{x' \sim P(\cdot \mid x, a)}[Q(x', \pi(x'))],
$$

where the expectation of a real function under a probability mass function is its integral
against the associated probability measure, taken to be $0$ when the function is not integrable.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Section 5, Eq. (8), where the rewards lie in $[0, 1]$.
