# The features of a linear MDP lie in an affine hyperplane

Let
$\mathbb{P}(\cdot \mid x, a)$, for $(x, a) \in S \times A$, be probability measures on a
measurable space $S$, for instance the values of the transition kernel of one stage of an episodic
Markov decision process.
Let $\phi : S \times A \to \mathbb{R}^d$ and $d$ signed measures
$\mu = (\mu^{(i)})_{i \in \iota}$ on $S$ satisfy
$\mathbb{P}(B \mid x, a) = \phi(x, a)^{\mathsf T} \mu(B)$, that is,
$\mathbb{P}(B \mid x, a) = \sum_i \phi(x, a)_i \, \mu^{(i)}(B)$, for all $(x, a)$ and every
measurable $B \subseteq S$, as at each stage of a linear MDP. Then, for all $(x, a)$,

$$
\phi(x, a)^{\mathsf T} \mu(S) = 1, \qquad
\phi(x, a)^{\mathsf T} \mu(B) \ge 0 \quad \text{for every measurable } B \subseteq S .
$$

If $S$ and $A$ are nonempty, the vector of total masses $\mu(S)$ is not $0$, so the image of
$\phi$ lies in the affine hyperplane $\{\psi \in \mathbb{R}^d : \psi^{\mathsf T} \mu(S) = 1\}$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Proposition A.1 and the remark after it.
