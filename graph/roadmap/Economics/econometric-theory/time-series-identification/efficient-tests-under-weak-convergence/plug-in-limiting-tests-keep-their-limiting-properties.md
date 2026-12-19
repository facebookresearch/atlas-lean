# The plug-in efficient limiting test keeps its limiting properties

In the setting of [tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md), let $\varphi^*_S : S \to [0, 1]$ be a level-$\alpha$ test in the limiting problem that maximizes weighted average power $\mathrm{WAP}$ subject to (5) and (6), suppose $\varphi^*_S$ is continuous at $\mu_P$-almost every point of $S$, and define $\hat\varphi^*_T = \varphi^*_S \circ h_T$.

**Theorem.** For every model $m \in \mathcal M$:

1. $\int \hat\varphi^*_T\, dF_T(m, \theta) \to \int \varphi^*_S\, dP(\theta)$ for every $\theta \in \Theta$;
2. $\hat\varphi^*_T$ satisfies (8), (10) and (11), so $\hat\varphi^*_T \in \mathcal C$;
3. $\mathrm{WAP}_T(\hat\varphi^*_T, m) \to \mathrm{WAP}(\varphi^*_S)$.

**Proof.** *A limit lemma.* Let $g : S \to \mathbb R$ be measurable, bounded by $M$, and continuous at $\mu_P$-almost every point. Since every $P(\theta)$ is equivalent to $\mu_P$, the discontinuity set of $g$ is $P(\theta)$-null. By the [continuous mapping theorem on a Polish space](../../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md), $P_T(m, \theta) \circ g^{-1} \to P(\theta) \circ g^{-1}$ weakly on $\mathbb R$. These image measures are carried by $[-M, M]$, and the function $c(y) = \max\{-M, \min\{M, y\}\}$ is bounded and continuous and equals the identity there. Hence

$$
\int g\, dP_T(m, \theta) = \int c\, d\bigl(P_T(m, \theta) \circ g^{-1}\bigr) \to \int c\, d\bigl(P(\theta) \circ g^{-1}\bigr) = \int g\, dP(\theta).
$$

(1.) Apply the lemma to $g = \varphi^*_S$, and note that

$$
\int \hat\varphi^*_T\, dF_T(m, \theta) = \int \varphi^*_S\, dP_T(m, \theta)
$$

by the change of variables formula.

(2.) By part 1, for $\theta \in \Theta_0$ the limit of the rejection probability is $\int \varphi^*_S\, dP(\theta) \le \alpha$, which gives (8); for $\theta \in \Theta_1$ it is $\int \varphi^*_S\, dP(\theta) \ge \pi_0(\theta)$ by (5), which gives (10). For $f_S \in \mathcal F_S$, the function $g = (\varphi^*_S - \alpha) f_S$ is bounded and measurable, and it is continuous wherever both factors are, so outside a union of two $\mu_P$-null sets. By the lemma and the change of variables formula,

$$
\int (\hat\varphi^*_T - \alpha)(f_S \circ h_T)\, dF_T(m, \theta) \to \int g\, dP(\theta),
$$

which is $0$ for $\theta \in \bar\Theta_0$ by (6); this is (11).

(3.) The functions $a_T(\theta) = \int \hat\varphi^*_T\, dF_T(m, \theta)$ are measurable in $\theta$: the model's kernel property gives this for indicators, and linearity and monotone limits extend it to $\hat\varphi^*_T$. They take values in $[0, 1]$ and, by part 1, converge pointwise to $a(\theta) = \int \varphi^*_S\, dP(\theta)$, which is therefore measurable. By [dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md) with the constant dominating function $1$, which is $w$-integrable,

$$
\mathrm{WAP}_T(\hat\varphi^*_T, m) = \int a_T\, dw \to \int a\, dw = \mathrm{WAP}(\varphi^*_S).
$$

The source states this as part (i) of its Theorem 1 and says that its proof follows from the definition of weak convergence, the continuous mapping theorem and dominated convergence; the argument above writes it out.

## Depends on

- [Tests under a weak convergence assumption](testing-under-a-weak-convergence-assumption.md)

## Proof depends on

- [Continuous mapping theorem on a Polish space](../../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md): applied to $g$ with its $\mu_P$-null discontinuity set.
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): the limit of weighted average power.

## Sources

- U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica* 79(2):395–435, 2011, <https://doi.org/10.3982/ECTA7793>: Section 2.4, Theorem 1(i) and the sentence following the unit root example on the method of proof.
