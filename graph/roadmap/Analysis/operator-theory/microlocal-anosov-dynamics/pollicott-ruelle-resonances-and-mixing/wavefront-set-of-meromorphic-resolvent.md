# Wavefront set of the meromorphic Anosov resolvent kernel

The Schwartz kernel of the holomorphic part $R_H(\lambda)$ of the meromorphic Anosov resolvent has twisted wavefront set contained in the union of the diagonal, the forward flowout inside $p^{-1}(0)$, and $E_u^* \times E_s^*$, enabling distributional pullback to the diagonal for trace formulas.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$ with symplectic lift $\Phi_t$ on $T^*M \setminus 0$ and characteristic set $\Sigma_p = p^{-1}(0) \setminus 0 = (E_s^* \oplus E_u^*) \setminus 0$. Define the conormal diagonal and forward bicharacteristic relation

$$
\Delta(T^*M \setminus 0) = \{(x, \xi; x, \xi) : (x, \xi) \in T^*M \setminus 0\},
$$

$$
\Omega_+ = \bigl\{(\Phi_t(y, \eta); y, \eta) : t \ge 0,\ (y, \eta) \in \Sigma_p\bigr\}.
$$

**Theorem (Dyatlov–Zworski resolvent wavefront bound).** For every $\lambda_0 \in \mathbb{C}$, let $R_H(\lambda)$ be the holomorphic part of $R(\lambda) = (\mathbf{P} - \lambda)^{-1}$ near $\lambda_0$ and $\Pi_{\lambda_0}$ the spectral projector (zero if $\lambda_0 \notin \operatorname{Res}(\mathbf{P})$). Viewed as distributional Schwartz kernels on $M \times M$, their twisted wavefront sets satisfy

$$
\mathrm{WF}'(R_H(\lambda)) \subseteq \Delta(T^*M \setminus 0) \cup \Omega_+ \cup \bigl(E_u^* \times E_s^*\bigr)
$$

for $\lambda$ near $\lambda_0$, and

$$
\mathrm{WF}'(\Pi_{\lambda_0}) \subseteq E_u^* \times E_s^*.
$$

In particular, $\mathrm{WF}'(\Pi_{\lambda_0})$ is disjoint from the diagonal $\Delta(T^*M \setminus 0)$ (since $E_u^* \cap E_s^* = \{0\}$), so the flat trace $\operatorname{tr}^\flat(\Pi_{\lambda_0})$ is well-defined and equals $\operatorname{rank}(\Pi_{\lambda_0})$.

## Depends on

- [Pollicott–Ruelle resonant states and wavefront sets](pollicott-ruelle-resonant-states-and-wavefront-set.md)
- [Schwartz kernel theorem](../../../distributions/oscillatory-integrals-and-kernels/schwartz-kernel-theorem.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)

## Proof depends on

- [Pollicott–Ruelle resonant states and wavefront sets](pollicott-ruelle-resonant-states-and-wavefront-set.md)
- [Microlocal radial source estimate at the stable conormal bundle](../anisotropic-sobolev-and-radial-estimates/microlocal-radial-source-estimate.md)
- [Microlocal radial sink estimate at the unstable conormal bundle](../anisotropic-sobolev-and-radial-estimates/microlocal-radial-sink-estimate.md)
- [Schwartz kernel theorem](../../../distributions/oscillatory-integrals-and-kernels/schwartz-kernel-theorem.md)
- [Pushforward and Schwartz kernel wavefront calculus](../../../distributions/wavefront-sets/pushforward-and-kernel-wavefront-calculus.md)

## Sources

- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, Proposition 3.3, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
