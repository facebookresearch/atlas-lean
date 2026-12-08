# Extinction in the infinite-variant SIR model

This page concerns an SIR epidemic model in which countably many pathogen variants compete for one host population. It asks what happens to the total infected population in the long run when the basic reproduction number of the pathogen is at most one.

**Model.** A host population with susceptibles $S(t)$ is infected by countably many pathogen variants $n \in \mathbb{N}$ with infected densities $I_n(t)$:

$$S'(t) = \Lambda - \theta S(t) - \sum_{k\ge0}\beta_k S(t) I_k(t), \qquad I_n'(t) = \beta_n S(t) I_n(t) - \gamma_n I_n(t),$$

with $S(0) = S_0 > 0$ and $(I_n(0)) = (I^0_n) \in \ell^1_+$, the set of non-negative summable real sequences. Here $\Lambda, \theta > 0$ are recruitment and natural death, and $0 < \beta_0 \le \beta_n \le \beta^\infty$, $0 < \gamma_0 \le \gamma_n \le \gamma^\infty$ are the transmission and recovery rates of variant $n$ (no mutation between variants). Define the maximal fitness and basic reproduction number

$$\alpha^* = \sup_n \frac{\beta_n}{\gamma_n}, \qquad \mathcal{R}_0 = \frac{\Lambda}{\theta}\alpha^*.$$

The finite-$\omega$-limit assumption is that the sequences $(\gamma_n)$ and $(\beta_n/\gamma_n)$ have finite $\omega$-limit sets, where the $\omega$-limit set of a sequence is the set of limits of its convergent subsequences.

**Proposition.** If $\mathcal{R}_0 < 1$, or $\mathcal{R}_0 = 1$ (under the finite-$\omega$-limit assumption), then $\sum_n I_n(t) \to 0$ as $t \to \infty$.

## Sources

- Jean-Baptiste Burie, Arnaud Ducrot and Quentin Griette, "Asymptotic behavior of an epidemic model with infinitely many variants", Journal of Mathematical Biology 87 (2023), 40, <https://doi.org/10.1007/s00285-023-01975-9>; numbering as in arXiv:2305.05699: Proposition 2.5.
