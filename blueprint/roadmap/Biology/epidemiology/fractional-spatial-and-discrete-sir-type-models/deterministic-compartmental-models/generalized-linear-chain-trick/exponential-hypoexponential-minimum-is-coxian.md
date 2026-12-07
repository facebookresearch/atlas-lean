# Exponential-hypoexponential minimum is Coxian

This page concerns the time until the first of two independent events: an exponential event, and the completion of a chain of exponential stages. It identifies the law of that time as a phase-type distribution and gives its mean.

**Setting.** A continuous phase-type distribution with parameters $(\boldsymbol\alpha, \mathbf A)$ is the law of the absorption time of a continuous-time Markov chain with $k$ transient states and one absorbing state, started from the distribution $\boldsymbol\alpha$ on the transient states. Its generator $\mathbf A$ is the $k\times k$ transient block of the rate matrix: off-diagonal entries are non-negative, and diagonal entries are minus the total exit rates. A Coxian distribution is the absorption time of such a chain whose transient states are visited in order: from state $i$ the chain moves to state $i+1$ or goes straight to the absorbing state. A bidiagonal generator has nonzero entries only on the diagonal, entries $(i,i)$, and on the superdiagonal, entries $(i,i+1)$. $\mathrm{Exp}(\mu)$ is the exponential distribution with rate $\mu > 0$. A hypoexponential time with rates $\lambda_1, \dots, \lambda_k > 0$ is the sum of $k$ independent exponential times with rates $\lambda_i$. $\mathbf e_1$ is the first standard basis vector of length $k$, and an empty product equals 1.

**Theorem.** The minimum of an $\mathrm{Exp}(\mu)$ time and an independent hypoexponential time with rates $\lambda_1, \dots, \lambda_k$ is Coxian with $\boldsymbol\alpha = \mathbf e_1$ and bidiagonal generator with diagonal $-(\lambda_i + \mu)$ and superdiagonal $\lambda_i$, with mean

$$\sum_{j=1}^k \frac{1}{\lambda_j + \mu} \prod_{i=1}^{j-1}\frac{\lambda_i}{\lambda_i + \mu}.$$

## Sources

- Paul J. Hurtado and Cameron Richards, "Finding Reproduction Numbers for Epidemic Models and Predator-Prey Models of Arbitrary Finite Dimension Using the Generalized Linear Chain Trick", *Bulletin of Mathematical Biology* 87 (2025), 89, <https://doi.org/10.1007/s11538-025-01467-5>. Preprint version: arXiv:2008.06768 (2020), Theorem 6 (appendix on the minimum of an exponential and a hypoexponential random variable), <https://doi.org/10.48550/arXiv.2008.06768>.
