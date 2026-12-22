# Clock and epoch lengths of the variable-size coalescent

Let $\lambda(u) = 1/f(u)$ be the coalescence intensity of a population whose relative size $f$ is strictly positive, and $\Lambda(t) = \int_0^t \lambda(u)\, du$ its integrated intensity. Tavaré (2004, Section 2.4) shows that the ancestral process $A^v_n$ of a sample of $n$ is a time-inhomogeneous pure death process that jumps from $j$ to $j - 1$ at rate $j(j - 1)\lambda(t)/2$ (equation (2.4.7)), and that it is the constant-size ancestral process $A_n$ run on the clock $\Lambda$: $A^v_n(t) = A_n(\Lambda(t))$ (equation (2.4.8)), so $P(A^v_n(t) = j) = g_{nj}(\Lambda(t))$ with Tavaré's formula $g_{nj}$. If $T_n, \dots, T_2$ are the constant-size holding times and $S_j = T_n + \dots + T_j$, the variable-size holding times are

$$T^v_n = \Lambda^{-1}(S_n), \qquad T^v_j = \Lambda^{-1}(S_j) - \Lambda^{-1}(S_{j+1}), \quad j = n - 1, \dots, 2$$

(equation (2.4.9)), with joint density $\prod_{j=2}^n \binom j2 \lambda(s_j)\exp\bigl(-\binom j2(\Lambda(s_j) - \Lambda(s_{j+1}))\bigr)$ in the partial sums $s_j = t^v_j + \dots + t^v_n$ of the variable-size holding times, with $s_{n+1} = 0$ (equation (2.4.6)). Unlike the independent exponentials of the constant-size case, the $T^v_j$ are in general dependent, since each is a function of several partial sums $S_j$; $(S_{n+1} = 0, S_n, \dots, S_2)$ is a Markov chain. Section 2.4 assumes $\Lambda(t) \to \infty$, so that a common ancestor is reached with probability one; when $\Lambda(\infty) < \infty$ two lineages never coalesce with probability $e^{-\Lambda(\infty)} > 0$, by $P(T_2 > t) = e^{-\Lambda(t)}$ (equation (2.4.4)).

## Depends on

- [Cumulative coalescence intensity](cum-rate.md)
- [Kingman's block-counting generator](../../ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md): the constant-size rates of $A_n$.
- [Kingman holding times](../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md): the independent exponential variables $T_j$.
- [Standard epoch ends](../site-frequency-spectrum-under-exponential-growth/epoch-end.md): the partial sums $S_j$, including $S_{n+1}=0$.
- [Tavaré's formula for the number of ancestral lineages](../../ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md)

## Proof depends on

- [Finite-dimensional distributions of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md): the joint law at deterministic times for a fixed finite rate matrix.
- [Tavaré's formula](../../ancestral-lineage-counting-and-tavar-s-formula/exp-block-counting-generator-apply.md): the entries of the exponential of the block-counting generator.
- [Exponential distribution function](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md): the law of each independent waiting time on the standard clock.
- [Fundamental theorem for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the integral of the derivative of a conditional survival function on a finite interval.
- [Holding times under exponential growth](../site-frequency-spectrum-under-exponential-growth/growth-times.md): the transformed epoch lengths for the dependence example.
- [Hypoexponential law of sums of independent exponentials](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/has-law-sum-hypoexp-measure.md): the density of $S_2$ for the distinct rates $\binom j2$, $2\le j\le n$.

## Expansion

- Local absolute continuity and strict increase of $\Lambda$, with inverse on $[0,\Lambda(\infty))$.
- Identification of $A_n(\Lambda(\cdot))$ with the pure death process of rates $\binom j2\lambda(t)$.
- The conditional waiting-time law after entry into state $j\ge 2$ at a finite time, including the mass at infinity when $\Lambda(\infty)<\infty$.
- The inverse-clock representation of the holding times and their joint density for $\Lambda(\infty)=\infty$.
- Dependence of $T^v_3$ and $T^v_2$ for $n=3$ and $f(t)=e^{-t}$.
- The probability $P(S_2\ge \Lambda(\infty))$ of never reaching a common ancestor when $\Lambda(\infty)<\infty$.

## Sources

- S. Tavaré, Ancestral inference in population genetics, in *Lectures on Probability Theory and Statistics*, Lecture Notes in Math. 1837, Springer, 2004, 1–188, Section 2.4, equations (2.4.4), (2.4.6)–(2.4.9).
- Original result: R. C. Griffiths and S. Tavaré, Sampling theory for neutral alleles in a varying environment, Philos. Trans. R. Soc. Lond. B 344 (1994), 403–410. <https://doi.org/10.1098/rstb.1994.0079> The time-change representation follows Tavaré (2004), Section 2.4.
