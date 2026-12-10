# Expected cost of conditional Monte Carlo

This page concerns the computational cost of the conditional Monte Carlo (split-path) estimator for a stochastic reaction network. It answers how many reaction events must be simulated, on average, to produce one group of branched paths that share their past up to a split time.

**Setting.** A stochastic reaction network with $d$ species and reactions $r = 1,\dots,R$ (reaction vectors $\zeta_r \in \mathbb{Z}^d$, intensities $\lambda_r$) is the continuous-time Markov chain

$$X(t) = X(0) + \sum_{r=1}^R Y_r\Big(\int_0^t \lambda_r(X(s))\,ds\Big)\zeta_r$$

with independent unit-rate Poisson processes $Y_r$ and initial law $\nu$. Assume it is non-explosive, that is, with probability one it makes only finitely many jumps in any finite time interval. A reaction event is one jump of $X$. Write $\lambda_0 = \sum_r \lambda_r$ for the total intensity, and $\mathbb{E}_\nu$ for the expectation when $X(0)$ has law $\nu$ and the process starts at time $0$. Let $t > 0$ be the fixed time of interest. Fix a split time $t - h$ with $h \in [0,t]$ and an integer $m \ge 1$. Simulate one path $X_1$ on $[0, t-h]$, and from its endpoint $X_1(t-h)$ simulate $m$ conditionally independent continuations $X_{11},\dots,X_{1m}$ on $[t-h, t]$, each equal to $X_1$ on $[0, t-h]$. This gives one group $\{X_{1j}\}_{j=1}^m$. For times $0 \le a \le b \le t$, $\int_a^b \lambda_0(X(s))\,ds$ is the total intensity of the path $X$ accumulated over the times $s$ from $a$ to $b$. Below, the first integral is over $[0, t-h]$, from $0$ to $t-h$, and the second integral, $\int_{t-h}^t \lambda_0(X(s))\,ds$, is over $[t-h, t]$, from $t-h$ to $t$.

**Theorem (cost).** The expected number of reaction events needed to produce one group $\{X_{1j}\}_{j=1}^m$ is

$$\mathbb{E}_\nu\Big[\int_0^{t-h}\lambda_0(X(s))\,ds\Big] + m\,\mathbb{E}_\nu\Big[\int_{t-h}^t \lambda_0(X(s))\,ds\Big].$$

## Sources

- David F. Anderson and Kurt W. Ehlert, "Conditional Monte Carlo for Reaction Networks", *SIAM Journal on Scientific Computing* 44 (2022), A993–A1019, <https://doi.org/10.1137/21m144267x>. Preprint version: arXiv:1906.05353 (2019), the theorem on the expected number of reactions (Proofs section, subsection 'Theorem regarding the expected number of reactions'), <https://doi.org/10.48550/arXiv.1906.05353>.
