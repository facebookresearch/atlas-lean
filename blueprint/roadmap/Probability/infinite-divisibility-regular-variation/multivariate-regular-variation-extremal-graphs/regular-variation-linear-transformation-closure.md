# Closure of multivariate regular variation under linear maps

A nonzero linear image $X = A Z$ of a multivariate regularly varying vector $Z$ remains multivariate regularly varying with the same index $\alpha > 0$ whenever the exponent measure of $Z$ does not concentrate on the kernel of $A$.

Let $Z$ be a multivariate regularly varying random vector in $\mathbb{R}^p$ with tail index $\alpha > 0$, scaling function $b$, and exponent measure $\nu_Z$ on $[-\infty, \infty]^p \setminus \{0\}$. Let $A \in \mathbb{R}^{d \times p}$ be a deterministic matrix such that $\nu_Z(\{z \in \mathbb{R}^p : A z \ne 0\}) > 0$. Then $X = A Z$ is multivariate regularly varying on $[-\infty, \infty]^d \setminus \{0\}$ with the same tail index $\alpha$ and scaling function $b$, and its exponent measure is the pushforward

$$
\nu_X(B) = \nu_Z\bigl(\{z \in \mathbb{R}^p : A z \in B\}\bigr)
$$

for every Borel set $B \subseteq [-\infty, \infty]^d \setminus \{0\}$ bounded away from $0$.

In particular, if $Z_1, \dots, Z_p$ are independent positive random variables with $\mathbb{P}(Z_j > t) \sim c_j\, t^{-\alpha} L(t)$ ($c_j > 0$, $L$ slowly varying) and $A = [a_1 \cdots a_p] \in \mathbb{R}^{d \times p}$ has at least one nonzero column $a_j$, then $\nu_Z$ concentrates on the positive coordinate axes and the angular measure $H_X$ of $X = A Z$ is discrete on $\mathbb{S}^{d-1}$, given by

$$
H_X = \frac{\sum_{j : a_j \ne 0} c_j \|a_j\|^\alpha\, \delta_{a_j / \|a_j\|}}{\sum_{j : a_j \ne 0} c_j \|a_j\|^\alpha}.
$$

The hypothesis $\nu_Z(\{z : A z \ne 0\}) > 0$ is necessary: if $\nu_Z$ is supported inside $\ker(A)$, then the pushforward $\nu_Z \circ A^{-1}$ is the null measure on $[-\infty, \infty]^d \setminus \{0\}$, so $A Z$ is not regularly varying at scale $b$.

## Depends on

- [Multivariate regular variation and exponent measure](multivariate-regular-variation.md)
- [Polar-coordinate and angular measure characterization of multivariate regular variation](spectral-and-angular-measure-characterization.md)

## Proof depends on

- [Multivariate regular variation and exponent measure](multivariate-regular-variation.md)
- [Polar-coordinate and angular measure characterization of multivariate regular variation](spectral-and-angular-measure-characterization.md)

## Sources

- S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer (2007), [DOI:10.1007/978-0-387-45024-7](https://doi.org/10.1007/978-0-387-45024-7), Chapter 6, Lemma 6.1 and Proposition 6.1 (pp. 180–183).
- C. Klüppelberg and M. Krali, *Estimating an extreme Bayesian network via scalings*, Journal of Multivariate Analysis 181 (2021), 104672, [DOI:10.1016/j.jmva.2020.104672](https://doi.org/10.1016/j.jmva.2020.104672), Section 2.
