# Meromorphic continuation of the Anosov resolvent

For any smooth Anosov flow $\varphi_t = e^{tX}$ on a closed manifold $M$ and smooth Hermitian bundle $\mathcal{E} \to M$, the resolvent $R(\lambda) = (-i \mathcal{L}_X - \lambda)^{-1}$ continues meromorphically from $\{\operatorname{Im}\lambda \gg 1\}$ to $\mathbb{C}$ as operators $C^\infty(M; \mathcal{E}) \to \mathcal{D}'(M; \mathcal{E})$ with finite-rank poles.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$, let $\mathcal{E} \to M$ be a smooth Hermitian vector bundle with smooth flow lift $\varphi_{-t}^*$, and let $\mathbf{P} = -i \mathcal{L}_X$. For $\operatorname{Im}\lambda > C_1$, the forward resolvent

$$
R(\lambda) f = (\mathbf{P} - \lambda)^{-1} f = i \int_0^\infty e^{i\lambda t} \varphi_{-t}^* f\,dt
$$

defines a holomorphic family of bounded operators on $L^2(M; \mathcal{E})$.

**Theorem (Butterley–Liverani, Faure–Sjöstrand, Dyatlov–Zworski).** The resolvent $R(\lambda) : C^\infty(M; \mathcal{E}) \to \mathcal{D}'(M; \mathcal{E})$ admits a unique meromorphic continuation to all $\lambda \in \mathbb{C}$, obtained by gluing the half-plane meromorphic inverses on $\{\operatorname{Im}\lambda > -C_0\}$ as $C_0 \to +\infty$. Its poles form a discrete subset $\operatorname{Res}(\mathbf{P}) \subset \mathbb{C}$, called the **Pollicott–Ruelle resonances** of $\mathbf{P}$, and the principal part of $R(\lambda)$ at every pole $\lambda_0 \in \operatorname{Res}(\mathbf{P})$ consists of finite-rank operators.

## Depends on

- [Fredholm property of the Anosov generator on anisotropic Sobolev spaces](../anisotropic-sobolev-and-radial-estimates/fredholm-property-of-anosov-generator.md)
- [Independence of Pollicott–Ruelle resonances from the escape function](../anisotropic-sobolev-and-radial-estimates/independence-of-resonances-from-escape-function.md)

## Proof depends on

- [Fredholm property of the Anosov generator on anisotropic Sobolev spaces](../anisotropic-sobolev-and-radial-estimates/fredholm-property-of-anosov-generator.md)
- [Independence of Pollicott–Ruelle resonances from the escape function](../anisotropic-sobolev-and-radial-estimates/independence-of-resonances-from-escape-function.md)

## Sources

- O. Butterley and C. Liverani, *Smooth Anosov flows: correlation spectra and stability*, J. Mod. Dyn. 1 (2007), no. 2, 301–322, Theorem 1, [DOI: 10.3934/jmd.2007.1.301](https://doi.org/10.3934/jmd.2007.1.301).
- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, Theorem 1.4, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, §3.2, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
