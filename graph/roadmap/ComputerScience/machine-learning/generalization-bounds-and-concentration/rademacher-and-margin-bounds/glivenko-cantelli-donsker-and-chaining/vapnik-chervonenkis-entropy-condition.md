# Vapnik-Chervonenkis necessary and sufficient entropy condition for uniform convergence

Empirical means converge to expectations uniformly over a bounded class, almost surely, exactly when the expected random entropy of the class grows sublinearly in the sample size at every scale.

Let $(Z, \mathcal{A}, P)$ be a probability space, $Z_1, Z_2, \dots$ i.i.d. with law $P$, and $F$ a nonempty class of measurable functions $f : Z \to [-1, 1]$ satisfying the measurability conditions of the source (for instance $F$ countable). For $\varepsilon > 0$ let $N(\varepsilon, F, z_1^n)$ be the minimal number of $\varepsilon$-balls in the empirical metric $\max_{i \le n} |f(z_i) - g(z_i)|$ needed to cover $\{(f(z_1), \dots, f(z_n)) : f \in F\}$, and let $H_n(\varepsilon) = \mathbb{E} \log N(\varepsilon, F, Z_1^n)$ be the random entropy.

**Theorem (Vapnik-Chervonenkis).** The following are equivalent:

1. $\sup_{f \in F} \big| \frac{1}{n}\sum_{i=1}^{n} f(Z_i) - \mathbb{E}_P f \big| \to 0$ almost surely as $n \to \infty$;
2. for every $\varepsilon > 0$,

$$
\lim_{n \to \infty} \frac{H_n(\varepsilon)}{n} = 0 .
$$

For classes of indicator functions this reduces to $\mathbb{E} \log \Delta_F(Z_1, \dots, Z_n) = o(n)$, where $\Delta_F$ counts the distinct traces of $F$ on the sample.

## Expansion

Sufficiency follows from symmetrization with a ghost sample, a finite cover of the class on the double sample at scale $\varepsilon$, Hoeffding's inequality and a union bound weighted by the random covering number, then Borel-Cantelli via subadditivity of the entropy. Necessity shows that if $H_n(\varepsilon)/n$ stays above a positive constant, then with positive probability the class contains functions whose sample averages oscillate by order $\varepsilon$, using a combinatorial lemma producing large well-separated subsets. A good expansion adds pages for random entropy, its subadditivity and the oscillation lemma.

## Depends on

- [Uniform convergence property and eps-representative samples](../../../pac-learning/agnostic-pac-learning-and-uniform-convergence/uniform-convergence-property-and-eps-representative-samples.md)
- [Empirical Covering Number](../../rademacher-complexity/empirical-covering-number.md)

## Proof depends on

- [Double-sample symmetrization: ghost samples and coordinate swaps](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/double-sample-symmetrization.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)

## Sources

- V. N. Vapnik, A. Ya. Chervonenkis, *Necessary and sufficient conditions for the uniform convergence of means to their expectations*, Theory of Probability and Its Applications 26(3) (1982), Theorems 1 and 2 (necessary and sufficient entropy conditions). <https://doi.org/10.1137/1126059>
