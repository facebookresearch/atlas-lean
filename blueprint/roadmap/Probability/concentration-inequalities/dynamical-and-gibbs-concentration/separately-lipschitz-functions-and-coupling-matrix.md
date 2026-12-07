# Separately bounded-difference observables and coupling matrices

For a dependent process $(X_1, \dots, X_n)$ on $\mathcal{X}^n$, coordinate sensitivities of an observable $f$ are measured by its oscillation vector $\underline{\delta}(f)$, while temporal or spatial dependence of the law $\mu$ is quantified by an upper-triangular coupling matrix $D$.

Let $(\mathcal{X}, \mathcal{B})$ be a standard Borel space and let $n \ge 1$. A measurable function $f : \mathcal{X}^n \to \mathbb{R}$ has **bounded coordinate oscillations** (is **separately Lipschitz** with respect to the discrete metric) if each coordinate oscillation

$$
\delta_i(f) = \sup\bigl\{|f(x_1, \dots, x_n) - f(y_1, \dots, y_n)| : x_j = y_j \text{ for all } j \neq i\bigr\} \qquad (1 \le i \le n)
$$

is finite; write $\underline{\delta}(f) = (\delta_1(f), \dots, \delta_n(f))$ in $[0, \infty)^n$.

Let $\mu$ be a probability measure on $\mathcal{X}^n$ with regular conditional distributions $\mu(\cdot \mid x_1^{i-1}, a)$ of the future block $(X_{i+1}, \dots, X_n)$ given $(X_1, \dots, X_{i-1}) = x_1^{i-1}$ and $X_i = a$. An upper-triangular matrix $D = (D_{ij})_{1 \le i, j \le n}$ with $D_{ii} = 1$, $D_{ij} = 0$ for $j < i$, and nonnegative entries $D_{ij} \ge 0$ for $j > i$ is an **upper-triangular coupling matrix for $\mu$** if for every $1 \le i < n$, $\mu$-almost every past prefix $x_1^{i-1}$, and $\mu(\cdot \mid x_1^{i-1})^{\otimes 2}$-almost all $(a, b) \in \mathcal{X}^2$, there exists a coupling $\pi$ of $\mu(\cdot \mid x_1^{i-1}, a)$ and $\mu(\cdot \mid x_1^{i-1}, b)$ on $\mathcal{X}^{n - i} \times \mathcal{X}^{n - i}$ such that

$$
\mathbb{P}_\pi(Y_j \neq Z_j) \le D_{ij} \qquad \text{for all } j \in \{i + 1, \dots, n\}.
$$

For an independent product measure, the identity matrix $D = I_n$ is a coupling matrix.

## Depends on

- [Functions with bounded differences are bounded](../mcdiarmid-s-inequality/abs-sub-le-sum-of-bounded-differences.md)

## Proof depends on

- [Functions with bounded differences are bounded](../mcdiarmid-s-inequality/abs-sub-le-sum-of-bounded-differences.md)

## Sources

- J.-R. Chazottes, P. Collet, C. Külske, and F. Redig, *Concentration inequalities for random fields via coupling*, Probab. Theory Relat. Fields 137(1–2) (2007), 201–225, Section 2, [Springer](https://doi.org/10.1007/s00440-006-0026-1).
- J.-R. Chazottes, *Concentration inequalities for random fields and dynamical systems*, in *Statistical Mechanics of Classical and Disordered Systems*, Springer Proceedings in Mathematics & Statistics 293, Springer (2019), 53–84, [Springer](https://doi.org/10.1007/978-3-030-29077-1_3).
