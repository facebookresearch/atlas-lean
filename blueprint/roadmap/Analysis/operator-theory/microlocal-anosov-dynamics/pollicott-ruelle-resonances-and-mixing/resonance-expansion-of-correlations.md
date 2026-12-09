# Asymptotic resonance expansion of correlations

Whenever the meromorphic resolvent $R(\lambda) = (-i X - \lambda)^{-1}$ satisfies a polynomial high-frequency bound on a strip $\{\operatorname{Im}\lambda \ge -\gamma\}$ containing finitely many resonances $\lambda_0, \dots, \lambda_K$, the correlation function of smooth observables admits an explicit finite exponential expansion up to $O(e^{-\gamma t})$.

Let $M$ be a closed smooth manifold with a smooth contact Anosov flow $\varphi_t = e^{tX}$ and normalized Liouville measure $\mu$. Suppose $\gamma > 0$ is such that no Pollicott–Ruelle resonance of $P = -i X$ lies on the line $\{\operatorname{Im}\lambda = -\gamma\}$, the strip $\{\operatorname{Im}\lambda > -\gamma\}$ contains finitely many resonances $\lambda_0, \lambda_1, \dots, \lambda_K$, and $R(\lambda)$ obeys a polynomial high-frequency bound $\|R(\lambda)\|_{H^{sG} \to H^{sG}} \le C(1 + |\operatorname{Re}\lambda|)^N$ for $\operatorname{Im}\lambda \ge -\gamma$ and $|\operatorname{Re}\lambda| \ge M_0$.

**Theorem (Resonance expansion of correlations).** There exist an integer $k \ge 1$ and a constant $C' > 0$ such that for all $f, g \in C^k(M; \mathbb{C})$ and all $t \ge 1$,

$$
\int_M (\varphi_{-t}^* f)\,\bar{g}\,d\mu = \sum_{\ell=0}^{K} \sum_{r=0}^{J(\lambda_\ell) - 1} \frac{(-i t)^r}{r!}\,e^{-i\lambda_\ell t}\,\bigl\langle (P - \lambda_\ell)^r \Pi_{\lambda_\ell} f,\, g \bigr\rangle + E(t; f, g),
$$

where the remainder satisfies $|E(t; f, g)| \le C' e^{-\gamma t} \|f\|_{C^k} \|g\|_{C^k}$.

## Depends on

- [Pollicott–Ruelle resonant states and wavefront sets](pollicott-ruelle-resonant-states-and-wavefront-set.md)
- [Dolgopyat high-frequency resolvent bound for contact Anosov flows](dolgopyat-high-frequency-resolvent-bound.md)

## Proof depends on

- [Pollicott–Ruelle resonant states and wavefront sets](pollicott-ruelle-resonant-states-and-wavefront-set.md)
- [Dolgopyat high-frequency resolvent bound for contact Anosov flows](dolgopyat-high-frequency-resolvent-bound.md)
- [Exponential decay of correlations for contact Anosov flows](exponential-decay-of-correlations-contact-anosov.md)

## Sources

- M. Tsujii, *Contact Anosov flows and the Fourier–Bros–Iagolnitzer transform*, Ergodic Theory Dynam. Systems 32 (2012), no. 6, 2083–2118, [DOI: 10.1017/S0143385711000605](https://doi.org/10.1017/S0143385711000605).
- S. Nonnenmacher and M. Zworski, *Decay of correlations for normally hyperbolic trapping*, Invent. Math. 200 (2015), no. 2, 345–438, §8, [DOI: 10.1007/s00222-014-0527-y](https://doi.org/10.1007/s00222-014-0527-y).
- M. Zworski, *Mathematical study of scattering resonances*, Bull. Math. Sci. 7 (2017), no. 1, 1–85, §3, [DOI: 10.1007/s13373-017-0099-4](https://doi.org/10.1007/s13373-017-0099-4).
