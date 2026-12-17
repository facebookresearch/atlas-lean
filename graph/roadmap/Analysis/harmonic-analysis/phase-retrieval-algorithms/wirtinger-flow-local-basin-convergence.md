# Local basin convergence of Wirtinger flow for Gaussian phase retrieval

With $m \ge c_0 n \log n$ independent Gaussian measurements, the Wirtinger flow objective satisfies the regularity condition with high probability on a constant-radius local basin around $x_0$, so Wirtinger flow started from spectral initialization converges linearly to $x_0$ up to global phase.

Let $x_0 \in \mathbb{C}^n \setminus \{0\}$ and let $a_1, \dots, a_m \in \mathbb{C}^n$ be independent complex Gaussian measurement vectors $a_j \sim \mathcal{N}(0, \frac{1}{2} I_n) + i\mathcal{N}(0, \frac{1}{2} I_n)$ with noiseless measurements $y_j = |\langle a_j, x_0 \rangle|^2$ (with the analogous theorem for real Gaussian vectors in $\mathbb{R}^n$). There exist universal constants $c_0, c_1, c_2, c_3, \varepsilon > 0$ such that whenever $m \ge c_0 n \log n$, with probability at least $1 - c_1 n^{-2}$:

1. The objective $f$ satisfies the regularity condition $\mathrm{RC}(\alpha, \beta, \varepsilon)$ on the basin $E(\varepsilon)$ for suitable $\alpha, \beta > 0$.
2. Starting from the spectral initialization $z_0$ (which lies in $E(\varepsilon)$ on the same high-probability event) with step size $\mu_k = \mu \le c_2 / n$, the Wirtinger flow iterates $z_{k+1} = z_k - (\mu / \|z_0\|_2^2) \nabla f(z_k)$ satisfy

$$
d_{\sim}(z_k, x_0) \le \varepsilon\,\left(1 - \frac{\mu}{c_3}\right)^{k/2} \|x_0\|_2 \qquad \text{for all } k \ge 0.
$$

## Depends on


- [Wirtinger flow regularity condition and deterministic linear convergence](wirtinger-flow-regularity-condition.md)
- [Spectral initialization for phase retrieval](spectral-initialization-for-phase-retrieval.md)
- [Wirtinger flow objective and complex gradient](wirtinger-flow-objective-and-gradient.md)

## Proof depends on


- [Wirtinger flow regularity condition and deterministic linear convergence](wirtinger-flow-regularity-condition.md)
- [Spectral initialization for phase retrieval](spectral-initialization-for-phase-retrieval.md)
- [Second moment of a Gaussian phase-retrieval curvature term](gaussian-phase-curvature-second-moment.md)
- [Concentration of the Gaussian spectral initialization matrix](gaussian-spectral-matrix-concentration.md)
- [Local smoothness from deterministic sensing bounds](wirtinger-flow-local-smoothness-bound.md)
- [Local curvature and smoothness imply Wirtinger flow regularity](wirtinger-flow-curvature-smoothness-rc.md)

## Expansion

- Prove the complex-Gaussian local curvature inequality uniformly on the radius-$1/8$ unit-signal basin. The directional second moment is available; the Hessian mean and concentration, their real quadratic-form consequence, the remaining Gaussian moment estimates, the fixed-direction lower-tail bound, and the covering argument over directions and radii still need to be accounted for (§§7.3, 7.6.2).
- Verify the deterministic smoothness hypotheses: control the sample covariance and the sensing-vector norms, and use the weighted spectral matrix bound to control the mixed quadratic form. On the intersection of the smoothness and uniform curvature events, apply the curvature–smoothness criterion to obtain regularity on the entire basin. The proof in §7.7 uses the norm bound $\max_{1\le r\le m}\|a_r\|_2^2\le 6n$ to obtain $\beta=3n+550$ and hence admit a step size of order $1/n$.
- Use the existing spectral initialization page for basin entry. Account for the top-eigenvector and norm estimates in §7.8, the normalization used for the initializer, and the rescaling from a unit signal and a signal-norm step to the implemented initial-estimate-norm step. Combine initialization and regularity with the existing deterministic contraction on a common event, and establish that event's probability separately. The sensing-norm failure estimate in §7.1 contributes $m e^{-1.5n}$, whereas Theorem 3.3 prints $m e^{-1.5m}$. The §7.1 term cannot be bounded by $c_1n^{-2}$ uniformly over all $m\ge c_0n\log n$. Before concluding the target probability, handle the large-$m$ regime with a separate estimate or justified truncation, and verify that the resulting argument still gives the required basin and step-size bounds.
- Back the real-Gaussian analogue separately, including its basin conditions, initialization, and probability estimates; the complex-Gaussian moment and concentration pages do not supply those results.

## Sources

- E. J. Candès, X. Li, and M. Soltanolkotabi, *Phase retrieval via Wirtinger flow: Theory and algorithms*, IEEE Trans. Inform. Theory 61 (2015), 1985–2007, Theorem 3.3 and §7, [doi:10.1109/TIT.2015.2399924](https://doi.org/10.1109/TIT.2015.2399924).
