# Exact stationary mean evaluation (ESME)

This page concerns a linear reaction network whose rates are switched by a random Markov environment. It asks how the stationary mean of the network follows exactly from its mean at the end of a sojourn in each environment state, and how that mean compares with the averaged-rate prediction.

**Setting.** Let $Z$ be a stationary, irreducible continuous-time Markov chain on a countable set $\mathcal Z$ with generator $\Lambda$ (entry $\Lambda(z',z)$ is the rate from $z$ to $z'$), stationary distribution $\pi$ ($\Lambda\pi = 0$) and exit rates $\Lambda_0(z) = -\Lambda(z,z) = \sum_{z'\ne z}\Lambda(z',z)$. Let $\tau_n$ be the jump times of $Z$, and let $Z_{[0,t]}$ be the path of $Z$ on $[0,t]$. A reaction network $X$ on $\mathbb{N}^d$ with $M$ reactions has propensities that are affine in $x$ given the environment, $f(x\mid z) = \Gamma(z)x + \gamma(z)$, where $\Gamma(z)x$ and $\gamma(z)$ are the propensities of the first-order and the zero-order reactions. With stoichiometric matrix $\mathcal N$ (the $d\times M$ matrix whose columns are the change vectors of the reactions) write $A(z) = -\mathcal N\Gamma(z)$ and $b(z) = \mathcal N\gamma(z)$, so that conditional on the environment $\frac{d}{dt}E[X_t] = b(Z_t) - A(Z_t)E[X_t]$ path-wise. Assume every $A(z)$ has only eigenvalues with non-negative real part, and the joint process is ergodic. $E[X_\infty]$ is the stationary mean of $X$.

For an enumeration $z_0, z_1, \dots$ of $\mathcal Z$, $\Lambda$ is read as a matrix and $\pi$ as a column vector. $\operatorname{diag}(A(z))$ is the block-diagonal $|\mathcal Z|d\times|\mathcal Z|d$ matrix with diagonal blocks $A(z_0), A(z_1), \dots$, and $\operatorname{diag}(b(z))$ is the block-diagonal $|\mathcal Z|d\times|\mathcal Z|$ matrix whose $k$-th diagonal block is the column $b(z_k)$. $I_d$ is the $d\times d$ identity matrix and $\otimes$ is the Kronecker product. $E_\pi$ is the expectation over $Z$ with law $\pi$. The averaged-rate (quasi-steady-state) model replaces the propensities by $E_\pi[\Gamma(Z)]x + E_\pi[\gamma(Z)]$, with $\bar A = -\mathcal N E_\pi[\Gamma(Z)]$ and $\bar b = \mathcal N E_\pi[\gamma(Z)]$, and its stationary mean is $\bar A^{-1}\bar b$.

**Theorem (exact stationary mean, ESME).** Let $x(z)$ be the stationary mean of $X$ at the end of a sojourn of the environment in state $z$, i.e. $x(z) = E[\tilde Y_{2} \mid \tilde Z_1 = z]$ for the stationary version $(\tilde Y_n, \tilde Z_n)_n$ of the chain $(E[X(\tau_n)\mid Z_{[0,\tau_n]}], Z(\tau_n))_n$. Then the end-of-sojourn means $x(z)$ determine $E[X_\infty]$, and the stationary mean of the network is

$$E[X_\infty] = \sum_{z\in\mathcal Z}\pi(z)\,x(z).$$

In block form, with $\mathcal A = \operatorname{diag}(A(z))$, $\mathcal B = \operatorname{diag}(b(z))$ and $e$ the all-ones vector,

$$E[X_\infty] = (e^{\top}\otimes I_d)\,(\mathcal A - \Lambda\otimes I_d)^{-1}\,\mathcal B\,\pi .$$

## Remarks

The source's claims beyond the statement above. When only zero-order rates are modulated ($A(z) \equiv A$), $E[X_\infty] = A^{-1}E_\pi[b(Z)]$ coincides with the averaged-rate (quasi-steady-state) prediction $\bar A^{-1}\bar b$ (Sect. 2.4). When first-order rates are modulated the two generally differ, so environmental randomness is visible already in the stationary mean (Introduction). For $d = 1$ the block formula becomes $e^\top(\mathcal A - \Lambda)^{-1}\mathcal B\pi$, which matches a queueing-theory result of O'Cinneide and Purdue (Sinzger-D'Angelo, Startceva and Koeppl 2023, Remark 2).

## Sources

- M. Sinzger-D'Angelo, S. Startceva, H. Koeppl, "Bye bye, linearity, bye: quantification of the mean for linear CRNs in a random environment", Journal of Mathematical Biology (2023), Eqs. (2)–(6), Definitions 1–2, Introduction, Sect. 2.4, Theorem 3, Eq. (13) and Remark 2, Eq. (14), <https://doi.org/10.1007/s00285-023-01973-x>, PMCID PMC10423146.
