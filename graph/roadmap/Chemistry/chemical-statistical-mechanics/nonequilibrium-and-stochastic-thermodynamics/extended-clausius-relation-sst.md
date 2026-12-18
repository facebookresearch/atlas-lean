# Komatsu–Nakagawa–Sasa–Tasaki Extended Clausius Relation

For a Markov system coupled to several heat baths, the quasistatic excess heats weighted by the bath inverse temperatures equal the change of the symmetrized Shannon entropy of the steady state, up to corrections of second order in the degree of nonequilibrium.

Let $X$ be finite with an involution $x\mapsto x^{*}$ (time reversal), baths $\nu=1,\dots,K$ with inverse temperatures $\beta_{\nu}=\beta+\varepsilon\theta_{\nu}$ for fixed $\beta>0$, $\theta_{\nu}\in\mathbb{R}$ and $|\varepsilon|$ small, and parameters $\alpha$ in an open set $\mathcal{U}\subseteq\mathbb{R}^{k}$. Let $E(x;\alpha)$ be smooth in $\alpha$ with $E(x^{*};\alpha)=E(x;\alpha)$, and let $w^{\nu}_{\alpha,\varepsilon}(y\to x)$ be rates, smooth in $(\alpha,\varepsilon)$, with $w^{\nu}(y\to x)>0$ iff $w^{\nu}(x^{*}\to y^{*})>0$, local detailed balance $w^{\nu}(y\to x)/w^{\nu}(x^{*}\to y^{*})=e^{-\beta_{\nu}(E(x;\alpha)-E(y;\alpha))}$, even escape rates $\sum_{z}w^{\nu}(x\to z)=\sum_{z}w^{\nu}(x^{*}\to z)$, and irreducible total dynamics. Let $p_{\mathrm{ss}}(\cdot;\alpha,\varepsilon)>0$ be the stationary law, and define

$$
S_{\mathrm{sym}}(\alpha)=-\sum_{x}p_{\mathrm{ss}}(x)\ln\sqrt{p_{\mathrm{ss}}(x)\,p_{\mathrm{ss}}(x^{*})},\qquad J_{\nu}(p;\alpha)=\sum_{x\ne y}w^{\nu}_{\alpha,\varepsilon}(y\to x)\,p_{y}\,\big(E(x;\alpha)-E(y;\alpha)\big).
$$

For $\alpha,\alpha'=\alpha+\delta\alpha\in\mathcal{U}$, let $p(t)$ evolve with parameter $\alpha'$ from $p(0)=p_{\mathrm{ss}}(\alpha)$ and define the excess heat $Q^{\mathrm{ex}}_{\nu}=\int_{0}^{\infty}\big[J_{\nu}(p(t);\alpha')-J_{\nu}(p_{\mathrm{ss}}(\alpha');\alpha')\big]dt$. Then, uniformly for $\alpha$ in compact subsets of $\mathcal{U}$, as $\varepsilon\to0$ and $|\delta\alpha|\to0$,

$$
\sum_{\nu=1}^{K}\beta_{\nu}Q^{\mathrm{ex}}_{\nu}=S_{\mathrm{sym}}(\alpha')-S_{\mathrm{sym}}(\alpha)+O(\varepsilon^{2}|\delta\alpha|)+O(|\delta\alpha|^{2}).
$$

The term linear in $\delta\alpha$ coincides with the quasistatic excess heat, so the correction to the Clausius equality in quasistatic operations starts at order $\varepsilon^{2}$.

## Context

The relation extends the Clausius equality, and hence an entropy, to nonequilibrium steady states such as steady heat conduction, beyond linear response, which is the cornerstone of steady-state thermodynamics.

## Depends on

None.

## Proof depends on

None.

## Expansion

The excess heat is linear in $\delta\alpha$ to first order: $Q^{\mathrm{ex}}_{\nu}=-\sum_{x}c_{\nu}(x)\,(\mathcal{L}^{-1}\partial_{\alpha}p_{\mathrm{ss}}\cdot\delta\alpha)(x)+O(|\delta\alpha|^{2})$ for an explicit vector $c_{\nu}$ and the inverse $\mathcal{L}^{-1}$ of the master operator on mean-zero vectors. One then represents $p_{\mathrm{ss}}$ through a nonequilibrium partition-function or Zubarev-McLennan-type expansion in $\varepsilon$ and shows, using local detailed balance and time-reversal parity, that the first-order-in-$\varepsilon$ contributions to the two sides coincide, the antisymmetric part under $x\mapsto x^{*}$ cancelling against the symmetrized entropy. At $\varepsilon=0$ the identity reduces to the equilibrium Clausius equality up to a relative-entropy term of order $|\delta\alpha|^{2}$. Key sub-lemmas: smooth dependence of $p_{\mathrm{ss}}$ on $(\alpha,\varepsilon)$, exponential relaxation to the steady state, the parity decomposition of steady-state currents, and the second-order expansion of the steady state.

## Sources

- [T. S. Komatsu, N. Nakagawa, S. Sasa and H. Tasaki, Steady-State Thermodynamics for Heat Conduction: Microscopic Derivation, Phys. Rev. Lett. 100 (2008), 230602](https://doi.org/10.1103/PhysRevLett.100.230602)
