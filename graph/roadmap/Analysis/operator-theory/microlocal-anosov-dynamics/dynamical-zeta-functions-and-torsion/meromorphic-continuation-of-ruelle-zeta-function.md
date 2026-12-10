# Meromorphic continuation of the Ruelle zeta function

For any smooth Anosov flow on a closed manifold $M$ and any flat vector bundle $E_\rho$ (twisting $\mathbf{P}_k$ by the orientation bundle $o(E_s)$ if $E_s$ is non-orientable), the Ruelle dynamical zeta function $\zeta_{R,\rho}(s)$ extends meromorphically to all $s \in \mathbb{C}$, with every zero and pole determined by the Pollicott–Ruelle resonances on invariant differential forms.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$ of dimension $n \ge 3$ and let $E_\rho \to M$ be a flat complex vector bundle. Let $\mathcal{E}_0^k := \{\omega \in \Lambda^k T^*M : \iota_X \omega = 0\}$ ($0 \le k \le n - 1$) be the smooth bundle of $k$-forms annihilated by $\iota_X$. When the stable bundle $E_s$ is orientable, let $\mathbf{P}_k = -i \mathcal{L}_X$ act on $C^\infty(M; \mathcal{E}_0^k \otimes E_\rho)$; when $E_s$ is non-orientable, let $o(E_s)$ denote the flat real orientation line bundle of $E_s$ and let $\mathbf{P}_k = -i \mathcal{L}_X$ act on $C^\infty(M; \mathcal{E}_0^k \otimes E_\rho \otimes o(E_s))$, whose orientation character cancels the orbit-dependent sign of $\det(I - \mathcal{P}_\gamma^{-m})$ in the flat trace, leaving the uniform factor $(-1)^{\dim E_s}$.

**Theorem (Giulietti–Liverani–Pollicott, Dyatlov–Zworski).** The Ruelle zeta function $\zeta_{R,\rho}(s)$ admits a meromorphic continuation to all $s \in \mathbb{C}$. Moreover, every zero or pole $s_0 \in \mathbb{C}$ of $\zeta_{R,\rho}(s)$ has exact order

$$
\operatorname{ord}_{s = s_0} \zeta_{R,\rho}(s) = (-1)^{\dim E_s} \sum_{k=0}^{n-1} (-1)^k\, m_{\mathbf{P}_k}(i s_0),
$$

where $m_{\mathbf{P}_k}(\lambda_0) = \operatorname{rank} \Pi_{\lambda_0, k}$ is the algebraic multiplicity of $\lambda_0 = i s_0$ as a Pollicott–Ruelle resonance of $\mathbf{P}_k$ (zero if $i s_0 \notin \operatorname{Res}(\mathbf{P}_k)$).

## Depends on

- [Ruelle dynamical zeta function](ruelle-dynamical-zeta-function.md)
- [Atiyah–Bott–Guillemin flat-trace formula for Anosov flows](guillemin-flat-trace-formula.md)
- [Wavefront set of the meromorphic Anosov resolvent kernel](../pollicott-ruelle-resonances-and-mixing/wavefront-set-of-meromorphic-resolvent.md)

## Proof depends on

- [Ruelle dynamical zeta function](ruelle-dynamical-zeta-function.md)
- [Atiyah–Bott–Guillemin flat-trace formula for Anosov flows](guillemin-flat-trace-formula.md)
- [Wavefront set of the meromorphic Anosov resolvent kernel](../pollicott-ruelle-resonances-and-mixing/wavefront-set-of-meromorphic-resolvent.md)

## Sources

- P. Giulietti, C. Liverani, and M. Pollicott, *Anosov flows and dynamical zeta functions*, Ann. of Math. (2) 178 (2013), no. 2, 687–773, Theorem 1.1, [DOI: 10.4007/annals.2013.178.2.6](https://doi.org/10.4007/annals.2013.178.2.6).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, Theorem 1 and §4, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
