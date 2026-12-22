# Cramér–Rao decoding variance lower bound for Poisson neural populations

The variance of any regular stimulus decoder reading out an independent Poisson neural population is bounded below by the reciprocal population Fisher information scaled by the squared sensitivity of the decoder's mean estimate.

**Theorem.** Under the independent Poisson population encoding model with $C^1$ positive tuning curves $f_i : \Theta \to (0, \infty)$ over exposure $T > 0$, let $\hat{s} : \mathbb{N}^N \to \mathbb{R}$ be any square-integrable estimator of a scalar stimulus $s \in \Theta$ with differentiable mean $g(s) = \mathbb{E}_s[\hat{s}] = s + b(s)$ (where $b(s)$ is the bias) allowing differentiation under the count sum at $s$. Whenever $I_F(s) = T\sum_{i=1}^N f_i'(s)^2 / f_i(s) > 0$,

$$
\operatorname{Var}_s(\hat{s}) \ge \frac{\bigl(1 + b'(s)\bigr)^2}{T \sum_{i=1}^N f_i'(s)^2 / f_i(s)}.
$$

In particular, for an unbiased decoder ($b \equiv 0$), $\operatorname{Var}_s(\hat{s}) \ge I_F(s)^{-1}$. For a vector stimulus $s \in \Theta \subseteq \mathbb{R}^D$ and any regular real-valued estimator $\hat{\psi}$ unbiased for a differentiable scalar estimand $\psi$ on a neighborhood of $s$ ($\mathbb{E}_{s'}[\hat{\psi}] = \psi(s')$) when $\mathcal{I}_F(s) \succ 0$,

$$
\operatorname{Var}_s(\hat{\psi}) \ge \nabla\psi(s)^\top \mathcal{I}_F(s)^{-1} \nabla\psi(s).
$$

**Derivation.** Applying the Cramér–Rao inequality (and its multiparameter form) to the Poisson product family with respect to counting measure on $\mathbb{N}^N$ and substituting the exact population Fisher information formula yields both bounds immediately. Positivity $I_F(s) > 0$ (or $\mathcal{I}_F(s) \succ 0$) requires that the tuning gradients $\nabla f_i(s)$ span $\mathbb{R}^D$ at $s$.

## Depends on

- [Fisher information of an independent Poisson neural population](independent-poisson-population-fisher-information.md)
- [Cramér–Rao inequality](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)
- [Cramér–Rao inequality for a real estimand of a vector parameter](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao-multiparameter.md)

## Proof depends on

- [Fisher information of an independent Poisson neural population](independent-poisson-population-fisher-information.md)
- [Cramér–Rao inequality](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)
- [Cramér–Rao inequality for a real estimand of a vector parameter](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao-multiparameter.md)

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 3, §3.3, Eqs. (3.41)–(3.45). <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- L. F. Abbott and P. Dayan, "The effect of correlated variability on the accuracy of a population code," *Neural Computation* 11(1) (1999), 91–101. <https://doi.org/10.1162/089976699300016827>
