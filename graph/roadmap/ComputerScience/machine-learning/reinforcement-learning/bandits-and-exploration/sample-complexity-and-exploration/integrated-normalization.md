# Integrated normalization of the signed measures of a linear MDP

Let
$\mu = (\mu^{(i)})_{i \in \iota}$ be $d$ signed measures on a measurable space $S$, where $\iota$
is a finite type with $d$ elements. They satisfy the *integrated normalization* if

$$
\Big\lVert \int_S g \, d\mu \Big\rVert_2 \le \sqrt d
  \qquad \text{for every measurable } g : S \to [0, 1],
$$

where $\int_S g \, d\mu \in \mathbb{R}^\iota$ is the vector of the integrals
$\int_S g \, d\mu^{(i)}$ of $g$ against the signed measures $\mu^{(i)}$, Mathlib's integral of a
real function against a vector measure. For a linear MDP the condition is asked of its signed
measures $\mu_h$ at every stage $h$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1, which normalizes the second embedding $\mu^\star$ of a low-rank MDP by $\lVert \int \mu^\star(x) g(x) \, dx \rVert_2 \le \sqrt d$ for every function $g : \mathcal{X} \to [0, 1]$, and its footnote 2, which refers to the proof of Lemma B.1 of C. Jin, Z. Yang, Z. Wang and M. I. Jordan, arXiv:1907.05388v2, for this form.
