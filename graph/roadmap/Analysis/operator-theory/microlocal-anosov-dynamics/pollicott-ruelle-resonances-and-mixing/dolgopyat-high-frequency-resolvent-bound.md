# Dolgopyat high-frequency resolvent bound for contact Anosov flows

For every smooth contact Anosov flow on a closed manifold $M$, there is a horizontal strip $\{\operatorname{Im}\lambda \ge -\gamma,\ |\operatorname{Re}\lambda| \ge M_0\}$ ($\gamma > 0$) free of Pollicott–Ruelle resonances on which the resolvent $R(\lambda) = (-i X - \lambda)^{-1}$ satisfies a polynomial high-frequency bound.

Let $\varphi_t = e^{tX}$ be a smooth contact Anosov flow on a closed smooth manifold $M$ of dimension $2m + 1 \ge 3$ with contact form $\alpha$, and let $R(\lambda) = (-i X - \lambda)^{-1}$ be the meromorphic resolvent on scalar functions.

**Theorem (Liverani, Tsujii, Nonnenmacher–Zworski; building on Dolgopyat).** There exist constants $\gamma > 0$, $M_0 > 0$, $C > 0$, $N \ge 0$, and an admissible anisotropic Sobolev space $H^{sG}(M)$ (as well as an integer $k \ge 1$) such that $R(\lambda)$ has **no poles** in the high-frequency strip

$$
\Omega_{\gamma, M_0} := \bigl\{\lambda \in \mathbb{C} : \operatorname{Im}\lambda \ge -\gamma,\ |\operatorname{Re}\lambda| \ge M_0\bigr\},
$$

and obeys the polynomial resolvent bound

$$
\|R(\lambda)\|_{H^{sG}(M) \to H^{sG}(M)} \le C\,(1 + |\operatorname{Re}\lambda|)^N \qquad \text{for all } \lambda \in \Omega_{\gamma, M_0}
$$

(and consequently $|\langle R(\lambda) f, g \rangle| \le C (1 + |\operatorname{Re}\lambda|)^N \|f\|_{C^k} \|g\|_{C^k}$ for all $f, g \in C^k(M)$). Dolgopyat (1998) established this mechanism for transitive Anosov flows with $C^1$ jointly non-integrable stable and unstable foliations (such as geodesic flows on negatively curved surfaces); Liverani (2004), Tsujii (2010, 2012), and Nonnenmacher–Zworski (2015) established the general smooth contact Anosov case in arbitrary odd dimension.

## Expansion

- **Uniform non-integrability from contact geometry.** Derive a uniform quantitative lower bound for the temporal distance, the flow-time shift that closes a small four-legged stable–unstable rectangle, from nondegeneracy of $d\alpha$ on $E_s\oplus E_u$. Specify the stable and unstable directions in which the lower bound holds and control the error in the temporal-distance approximation.
- **Semiclassical rescaling and oscillatory cancellation.** Justify the reduction at $\lambda=h^{-1}(1+ih\nu)$ as $h\to0^+$ and account for negative real frequencies as well. The local FBI kernel estimate gives off-diagonal decay, but not the global high-frequency estimate. Establish either the Dolgopyat–Liverani cancellation bound in leafwise anisotropic norms or the corresponding Tsujii FBI-transform or Nonnenmacher–Zworski damped propagator bound.
- **Contraction and summation.** Prove high-frequency contraction of the damped transfer operator at logarithmic time $T\sim c\log|\operatorname{Re}\lambda|$, or establish the logarithmic resolvent-power estimate required by the block summation lemma. The lemma gives the conditional summation step in the Banach space where its hypotheses hold. Establish the needed bounds on, or transfer them to, the target space $H^{sG}(M)$ to obtain pole-freeness and the polynomial estimate throughout $\Omega_{\gamma,M_0}$.

## Depends on

- [Contact Anosov flow](../anosov-and-contact-flows/contact-anosov-flow.md)
- [Meromorphic continuation of the Anosov resolvent](analytic-fredholm-meromorphic-resolvent.md)
- [Faure–Sjöstrand anisotropic Sobolev spaces](../anisotropic-sobolev-and-radial-estimates/anisotropic-sobolev-space-faure-sjostrand.md)

## Proof depends on


- [Contact Anosov flow](../anosov-and-contact-flows/contact-anosov-flow.md)
- [Contact and Reeb properties of the canonical Liouville form on $SM$](../anosov-and-contact-flows/geodesic-vector-field-is-reeb-field.md)
- [Meromorphic continuation of the Anosov resolvent](analytic-fredholm-meromorphic-resolvent.md)
- [Non-stationary phase estimate](../../../distributions/oscillatory-integrals-and-kernels/non-stationary-phase-estimate.md)
- [Off-diagonal decay of the local FBI transfer kernel](local-fbi-kernel-decay.md)
- [Resolvent bounds from contracting logarithmic powers](resolvent-logarithmic-block-summation.md)

## Sources

- D. Dolgopyat, *On decay of correlations in Anosov flows*, Ann. of Math. (2) 147 (1998), no. 2, 357–390, [DOI: 10.2307/121012](https://doi.org/10.2307/121012).
- C. Liverani, *On contact Anosov flows*, Ann. of Math. (2) 159 (2004), no. 3, 1275–1312, Theorem 2.4, [DOI: 10.4007/annals.2004.159.1275](https://doi.org/10.4007/annals.2004.159.1275).
- M. Tsujii, *Quasi-compactness of transfer operators for contact Anosov flows*, Nonlinearity 23 (2010), no. 7, 1495–1545, [DOI: 10.1088/0951-7715/23/7/001](https://doi.org/10.1088/0951-7715/23/7/001).
- M. Tsujii, *Contact Anosov flows and the Fourier–Bros–Iagolnitzer transform*, Ergodic Theory Dynam. Systems 32 (2012), no. 6, 2083–2118, [DOI: 10.1017/S0143385711000605](https://doi.org/10.1017/S0143385711000605).
- S. Nonnenmacher and M. Zworski, *Decay of correlations for normally hyperbolic trapping*, Invent. Math. 200 (2015), no. 2, 345–438, §8, [DOI: 10.1007/s00222-014-0527-y](https://doi.org/10.1007/s00222-014-0527-y).
