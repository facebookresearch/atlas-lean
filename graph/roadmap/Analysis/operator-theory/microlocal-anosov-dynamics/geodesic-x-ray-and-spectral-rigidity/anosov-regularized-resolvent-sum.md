# Regularized resolvent sum of a mixing Anosov flow

Let $N$ be a closed connected smooth manifold and let $X$ generate a smooth flow $\varphi_t$ preserving a smooth positive probability measure $\mu$. Assume the flow is Anosov, meaning that $TN=\mathbb R X\oplus E^s\oplus E^u$ is a continuous invariant splitting with uniform exponential contraction on $E^s$ in forward time and on $E^u$ in backward time. Assume it is mixing for $\mu$: for every $a,b\in L^2(N,\mu)$, as $t\to+\infty$,

$$
\int_N (a\circ\varphi_t)\overline b\,d\mu\longrightarrow \left(\int_N a\,d\mu\right)\left(\int_N \overline b\,d\mu\right).
$$

Write $Pf=(\int_N f\,d\mu)1$. For $\operatorname{Re}\lambda>0$, take $R_{\mathrm f}(\lambda)=(\lambda-X)^{-1}$ and $R_{\mathrm b}(\lambda)=(\lambda+X)^{-1}$ as $L^2(N,\mu)$ resolvents. With this sign convention, their meromorphic continuations as operators from smooth functions to distributions both have a simple pole at $\lambda=0$ with residue $P$. Let $A_{\mathrm f}$ and $A_{\mathrm b}$ be the values at zero of the holomorphic parts $R_{\mathrm f}(\lambda)-P/\lambda$ and $R_{\mathrm b}(\lambda)-P/\lambda$, respectively. The regularized resolvent sum is $\Pi=A_{\mathrm f}+A_{\mathrm b}:C^\infty(N)\to\mathcal D'(N)$.

## Depends on

- [Ergodicity of volume-preserving Anosov flows and mixing of contact Anosov flows](../anosov-and-contact-flows/anosov-ergodicity-and-transitivity-of-contact-flows.md)
- [Zero resonance, ergodicity, and the invariant volume measure](../pollicott-ruelle-resonances-and-mixing/zero-resonance-and-srb-measure.md)
- [Wavefront set of the meromorphic Anosov resolvent kernel](../pollicott-ruelle-resonances-and-mixing/wavefront-set-of-meromorphic-resolvent.md)

## Proof depends on

None.

## Sources

- C. Guillarmou, "Invariant distributions and X-ray transform for Anosov flows", J. Differential Geom. 105 (2017), 177–208, doi:10.4310/jdg/1486522813, arXiv:1408.4732v2, equation (2.3), Lemma 2.5, and §2.3, equations (2.11)–(2.13) and the definition in Theorem 2.6.
