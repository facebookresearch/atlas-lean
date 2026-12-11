# Alignment and asymptotic sub-optimality of the Georgopoulos population vector decoder

For uniformly spaced cosine-tuned Poisson neurons, the Georgopoulos population vector aligns in expectation with the true stimulus direction, but for nonzero baseline firing its asymptotic angular error strictly exceeds the Cramér–Rao bound.

**Theorem.** Let $N \ge 4$ independent Poisson neurons have uniformly spaced preferred directions $\theta_k = 2\pi k / N$ ($k = 0, \dots, N - 1$) with unit preferred vectors $c_k = (\cos\theta_k, \sin\theta_k)^\top$ and cosine tuning curves $f_k(\theta) = r_0 + r_1\cos(\theta - \theta_k)$ over exposure $T > 0$, where $r_0 > r_1 > 0$. Define the *population vector* $V(n) = \sum_{k=0}^{N-1} n_k c_k$ and decoded angle $\hat{\theta}_{\mathrm{PV}} = \operatorname{atan2}(V_y, V_x)$.

1. The expected population vector points strictly along the true stimulus direction:

    $$
    \mathbb{E}_\theta[V] = \frac{N T r_1}{2}\begin{pmatrix}\cos\theta \\ \sin\theta\end{pmatrix}.
    $$

2. The component $V_\perp$ orthogonal to $(\cos\theta, \sin\theta)$ has mean $0$ and exact variance $\operatorname{Var}_\theta(V_\perp) = N T r_0 / 2$ (requiring $N \ge 4$ so that $\sum_{k=0}^{N-1} \cos(3\theta_k - 3\theta) = 0$). Defining the first-order asymptotic angular variance as the ratio of transverse variance to squared mean length gives

    $$
    \operatorname{Var}_{\mathrm{PV}}(\theta) = \frac{\operatorname{Var}_\theta(V_\perp)}{\|\mathbb{E}_\theta[V]\|_2^2} = \frac{2 r_0}{N T r_1^2}.
    $$

3. Meanwhile, as $N \to \infty$ the population Fisher information satisfies $I_F(\theta) / (N T) \to r_0 - \sqrt{r_0^2 - r_1^2}$, so the asymptotic efficiency ratio satisfies

    $$
    \frac{I_F(\theta)^{-1}}{\operatorname{Var}_{\mathrm{PV}}(\theta)} \longrightarrow \frac{r_1^2}{2 r_0\bigl(r_0 - \sqrt{r_0^2 - r_1^2}\bigr)} = \frac{r_0 + \sqrt{r_0^2 - r_1^2}}{2 r_0} \in \Bigl(\frac{1}{2}, 1\Bigr),
    $$

    proving that the population vector is strictly less efficient than the Cramér–Rao bound for all $r_0 > r_1 > 0$.

**Derivation.** Using $\sum_{k=0}^{N-1} \cos(\theta_k - \theta) = 0$, $\sum_{k=0}^{N-1} \cos^2(\theta_k - \theta) = N/2$, and $\sum_k \cos(\theta_k - \theta)\sin^2(\theta_k - \theta) = 0$ for $N \ge 4$ (at $N = 3$ this sum equals $-\frac{3}{4}\cos(3\theta) \ne 0$) yields parts 1 and 2. For part 3, the exact integral

$$
\frac{1}{2\pi}\int_0^{2\pi} \frac{r_1^2 \sin^2\phi}{r_0 + r_1\cos\phi}\, d\phi = r_0 - \sqrt{r_0^2 - r_1^2}
$$

evaluates the continuum Fisher information.

## Depends on

- [Parametric neural tuning curves and population encoding model](neural-tuning-curve-and-population-response.md)
- [Cramér–Rao decoding variance lower bound for Poisson neural populations](population-decoding-cramer-rao-bound.md)

## Proof depends on

- [Parametric neural tuning curves and population encoding model](neural-tuning-curve-and-population-response.md)
- [Cramér–Rao decoding variance lower bound for Poisson neural populations](population-decoding-cramer-rao-bound.md)

## Sources

- A. P. Georgopoulos, A. B. Schwartz, and R. E. Kettner, "Neuronal population coding of movement direction," *Science* 233(4771) (1986), 1416–1419. <https://doi.org/10.1126/science.3749885>
- H. S. Seung and H. Sompolinsky, "Simple models for reading neuronal population codes," *Proceedings of the National Academy of Sciences* 90(22) (1993), 10749–10753. <https://doi.org/10.1073/pnas.90.22.10749>
- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 3, §3.3. <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
