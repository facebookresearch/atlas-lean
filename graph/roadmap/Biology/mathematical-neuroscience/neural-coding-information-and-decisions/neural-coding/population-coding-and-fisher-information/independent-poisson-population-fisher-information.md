# Fisher information of an independent Poisson neural population

For a population of conditionally independent Poisson neurons with smooth positive tuning curves, the stimulus Fisher information decomposes additively across neurons as the sum of squared tuning derivatives divided by firing rates.

**Theorem.** Let $N \ge 1$ neurons follow the independent Poisson spike-count encoding model on an open stimulus domain $\Theta \subseteq \mathbb{R}^D$ over exposure $T > 0$ with $C^1$ strictly positive tuning curves $f_i : \Theta \to (0, \infty)$, so that the spike counts $n_1, \dots, n_N$ are conditionally independent with $n_i \mid s \sim \mathrm{Poisson}(T f_i(s))$. Then:

1. For a scalar stimulus ($D = 1$), the Fisher information at $s \in \Theta$ is

    $$
    I_F(s) = T \sum_{i=1}^N \frac{\bigl(f_i'(s)\bigr)^2}{f_i(s)}.
    $$

2. For a vector stimulus $s \in \Theta \subseteq \mathbb{R}^D$, the $D \times D$ Fisher information matrix is

    $$
    \mathcal{I}_F(s) = T \sum_{i=1}^N \frac{1}{f_i(s)}\, \nabla f_i(s)\, \nabla f_i(s)^\top.
    $$

**Derivation.** Differentiating the Poisson log-likelihood $\ell(s; n) = \sum_i [n_i \ln(T f_i(s)) - T f_i(s) - \ln(n_i!)]$ yields the score

$$
\nabla_s \ell(s; n) = \sum_{i=1}^N \frac{n_i - T f_i(s)}{f_i(s)}\, \nabla f_i(s).
$$

Because the centered counts $n_i - T f_i(s)$ are independent with mean $0$ and variance $T f_i(s)$, taking $\mathbb{E}[(\nabla_s\ell)(\nabla_s\ell)^\top]$ cancels all cross terms and gives $\mathcal{I}_F(s)$.

## Depends on

- [Parametric neural tuning curves and population encoding model](neural-tuning-curve-and-population-response.md)
- [Poisson spike-count encoding model](../../part-02/part-04/brain-and-cognitive-science/neural-measurement/poisson-spike-count-encoding.md)
- [Fisher information](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)
- [Fisher information operator](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/likelihood-inference-with-a-vector-parameter/fisher-information.md)

## Proof depends on

- [Parametric neural tuning curves and population encoding model](neural-tuning-curve-and-population-response.md)
- [Poisson spike-count encoding model](../../part-02/part-04/brain-and-cognitive-science/neural-measurement/poisson-spike-count-encoding.md)
- [Fisher information](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)

## Sources

- H. S. Seung and H. Sompolinsky, "Simple models for reading neuronal population codes," *Proceedings of the National Academy of Sciences* 90(22) (1993), 10749–10753. <https://doi.org/10.1073/pnas.90.22.10749>
- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 3, §3.3, Eqs. (3.44)–(3.45). <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
