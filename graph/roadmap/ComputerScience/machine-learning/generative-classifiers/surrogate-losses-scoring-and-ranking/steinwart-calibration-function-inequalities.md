# Steinwart's calibration-function characterization of loss comparisons

Steinwart's calibration function measures how small an excess surrogate risk forces an excess target risk, characterizing calibration and giving a general comparison inequality.

**Theorem (Steinwart's calibration inequality).** Let $L$ (surrogate) and $L_{\mathrm{tar}}$ (target) be supervised losses on $\mathcal Y\times\mathbb R$, and for a distribution $Q$ on $\mathcal Y$ write $\mathcal C_{L,Q}(t)=\int L(y,t)\,dQ(y)$, $\mathcal C^*_{L,Q}=\inf_t\mathcal C_{L,Q}(t)$, and similarly for $L_{\mathrm{tar}}$. Define the calibration function

$$
\delta_{\max}(\varepsilon,Q)=\inf\big\{\mathcal C_{L,Q}(t)-\mathcal C^*_{L,Q}:\ \mathcal C_{L_{\mathrm{tar}},Q}(t)-\mathcal C^*_{L_{\mathrm{tar}},Q}\ge\varepsilon\big\},
$$

with $\inf\emptyset=\infty$. Then $L$ is $L_{\mathrm{tar}}$-calibrated (small excess conditional $L$-risk forces small excess conditional $L_{\mathrm{tar}}$-risk) for $Q$ iff $\delta_{\max}(\varepsilon,Q)>0$ for all $\varepsilon>0$. If moreover $\delta(\varepsilon)=\inf_Q\delta_{\max}(\varepsilon,Q)>0$ for all $\varepsilon>0$ (uniform calibration over a class of conditional distributions) and $L_{\mathrm{tar}}$ is bounded, then for all distributions $P$ with conditionals in the class and all measurable $f$,

$$
\mathcal R_{L_{\mathrm{tar}},P}(f)-\mathcal R^*_{L_{\mathrm{tar}},P}\le \check\delta^{-1}\big(\mathcal R_{L,P}(f)-\mathcal R^*_{L,P}\big),
$$

where $\check\delta$ is the Fenchel–Legendre biconjugate of $\delta$ and $\check\delta^{-1}$ its generalized inverse.

## Expansion

Define inner (conditional) risks and their infima, then the calibration function and its biconjugate. Prove the pointwise characterization directly from the definition. For the integrated inequality apply Jensen's inequality to the convex minorant $\check\delta$ of $\delta$ on the conditional excess risks, and handle the measurability of $x\mapsto\delta_{\max}(\varepsilon,P(\cdot\mid x))$. Instantiate for binary classification to recover the $\psi$-transform.

## Depends on

- [Classification-calibrated loss](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)
- [Zhang's excess-risk comparison inequality for convex margin losses](convex-surrogate-excess-risk-comparison.md)

## Proof depends on

- [Classification-calibrated loss](../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)
- [Zhang's excess-risk comparison inequality for convex margin losses](convex-surrogate-excess-risk-comparison.md)

## Sources

- I. Steinwart, *How to compare different loss functions and their risks*, Constructive Approximation 26(2) (2007), Sections 2–3. <https://doi.org/10.1007/s00365-006-0662-3>
