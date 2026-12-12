# Low-rank matrix completion by alternating minimization

Jain, Netrapalli and Sanghavi gave the first recovery guarantee for alternating minimization in low-rank matrix completion: with enough random entries of an incoherent matrix and spectral initialization, it converges geometrically to the true matrix.

**Theorem (Jain–Netrapalli–Sanghavi, 2013).** Let $n \ge 2$ and $M = U^*\Sigma^*V^{*\mathsf T} \in \mathbb{R}^{n \times n}$ be a square matrix of rank $k \ge 1$ (the source states the theorem for $m \times n$ matrices with $n \ge m$, but its clipping step thresholds the $m$-dimensional left singular vectors at $2\mu\sqrt{k}/\sqrt{n}$, which for $n \gg m$ can zero out the whole initialization, for instance for a rank-one matrix with all entries equal and $n = 9m$; only the square case is claimed here), with singular values $\sigma_1^* \ge \cdots \ge \sigma_k^* > 0$, and $\mu$-incoherent singular vectors ($\|U^*_{i,\cdot}\|_2 \le \mu\sqrt{k/n}$ and $\|V^*_{j,\cdot}\|_2 \le \mu\sqrt{k/n}$ for all rows), and let each entry be observed independently with probability $p$; $\Omega$ is the set of observed entries and $P_\Omega$ keeps them. The algorithm AltMinComplete with parameter $T$: (1) splits $\Omega$ into $s = 2T + 1$ subsets $\Omega_0, \ldots, \Omega_{2T}$ that are independent Bernoulli masks: with $q = 1 - (1 - p)^{1/s}$, so that the union of $s$ independent Bernoulli$(q)$ masks is a Bernoulli$(p)$ mask, each observed entry independently receives a nonempty membership vector in $\{0, 1\}^s$ drawn from the product law of $s$ Bernoulli$(q)$ coordinates conditioned on being nonempty, and $\Omega_t$ is the set of observed entries whose vector has coordinate $t$ equal to $1$. Then $\Omega_0, \ldots, \Omega_{2T}$ are exactly distributed as independent Bernoulli$(q)$ samples of all entries, an entry may lie in several subsets, and $q \ge p/s$ by Bernoulli's inequality. This is the fresh-sample model the source's proof requires at each step (its Algorithm 2 describes the split as sampling with replacement); a split into mutually exclusive folds would not have independent folds, since an entry in one fold could not lie in another; (2) sets $\hat U_0$ to the top-$k$ left singular vectors of $\frac1qP_{\Omega_0}(M)$; (3) clipping: sets to zero every entry of $\hat U_0$ of magnitude greater than $2\mu\sqrt k/\sqrt n$ and orthonormalizes the columns; (4) for $t = 0, \ldots, T - 1$ computes $\hat V_{t+1} = \arg\min_V\|P_{\Omega_{t+1}}(\hat U_tV^{\mathsf T} - M)\|_F^2$ and $\hat U_{t+1} = \arg\min_U\|P_{\Omega_{T+t+1}}(U\hat V_{t+1}^{\mathsf T} - M)\|_F^2$; (5) returns $\hat U_T\hat V_T^{\mathsf T}$. There are global constants $C, C'$, with $C' \ge 1/\ln 2$, such that for every $0 < \varepsilon \le \|M\|_F/2$, if

$$
p > C\left(\frac{\sigma_1^*}{\sigma_k^*}\right)^2\frac{\mu^2k^{2.5}\log n\,\log(k\|M\|_F/\varepsilon)}{n\,\delta_{2k}^2} \qquad\text{with}\quad \delta_{2k} \le \frac{\sigma_k^*}{12k\sigma_1^*},
$$

then with high probability, for the integer $T = \lceil C'\ln(\|M\|_F/\varepsilon)\rceil \ge 1$, the output satisfies $\|M - \hat U_T\hat V_T^{\mathsf T}\|_F \le \varepsilon$. With $\kappa = \sigma_1^*/\sigma_k^*$ and the largest allowed $\delta_{2k} = 1/(12k\kappa)$, the condition reads $p > C''\kappa^4\mu^2k^{4.5}\log n\,\log(k\|M\|_F/\varepsilon)/n$. The restrictions $n \ge 2$ and $\varepsilon \le \|M\|_F/2$ keep the logarithms $\log n$, $\log(k\|M\|_F/\varepsilon)$ and $\ln(\|M\|_F/\varepsilon)$ at least $\ln 2$; a larger target error is implied by the case $\varepsilon = \|M\|_F/2$. Each fold has density $q \ge p/(2T + 1)$ with $2T + 1 = O(\log(\|M\|_F/\varepsilon))$, and the factor $\log(k\|M\|_F/\varepsilon)$ in the condition on $p$ is what pays for this division of the samples among the folds.

## Expansion

Each least-squares step is a noisy power-method step: writing $V_{t+1} = M^{\mathsf T}U_t(U_t^{\mathsf T}U_t)^{-1} + F_t$, the error term $F_t$ caused by observing only a random subset of entries is bounded in norm by a small multiple of the principal angle between $U_t$ and the true column space, using incoherence and matrix concentration for the random sampling operator. Hence the principal-angle distance contracts by a constant factor per iteration, provided the iterates remain incoherent, which the analysis maintains; each step uses a fresh mask $\Omega_{t+1}$ (respectively $\Omega_{T+t+1}$) that is independent of the previous masks and hence of the current iterate $\hat U_t$ (respectively $\hat V_{t+1}$), which is a function of those masks; the error term $F_t$ depends on both the fresh mask and the current iterate, and it is bounded by conditioning on the current iterate and applying the concentration bounds to the fresh mask alone. The spectral initialization starts within a constant principal angle.

Key unstated prerequisites needed before this node is ready for formalization:

- Incoherence and principal angles between subspaces.
- Least-squares updates as noisy power iterations and matrix concentration for random sampling.
- Spectral initialization with clipping.

## Depends on

None.

## Proof depends on

- [Power iteration converges to the dominant eigenvector up to sign](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/power-iteration-and-the-rayleigh-quotient/exists-sign-norm-normalize-sub-le.md)
- [Davis–Kahan sin θ theorem with a population eigengap](../../../../../Analysis/numerical-analysis/eigenvalue-error-bounds/davis-kahan-sin-theta-theorem.md)

## Sources

- P. Jain, P. Netrapalli and S. Sanghavi, "Low-rank matrix completion using alternating minimization", Proceedings of the 45th ACM Symposium on Theory of Computing (STOC 2013), 665–674, [doi:10.1145/2488608.2488693](https://doi.org/10.1145/2488608.2488693) (Algorithm 2, AltMinComplete, with sample splitting, spectral initialization, clipping and orthonormalization; Theorem 2.5 with the sampling condition and $\delta_{2k} \le \sigma_k^*/(12k\sigma_1^*)$).
