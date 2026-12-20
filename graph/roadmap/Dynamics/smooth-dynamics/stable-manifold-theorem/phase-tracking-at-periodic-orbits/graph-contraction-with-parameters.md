# Uniform contraction and parameter continuity for the graph equation

Use the data $D,V,\delta,B_p,S_p,b_p,G_p$ of the half-line graph equation. Let $X$ be the space of bounded continuous curves $[0,\infty)\to\mathbb R^n$ with norm $\|z\|_\infty=\sup_{t\ge0}\|z(t)\|$, and let $C=\{z\in X:\|z\|_\infty\le\delta\}$. Suppose the integrals defining $K_pz$ converge absolutely and give $K_pz\in X$ for every $p\in D$, $z\in C$. For each fixed $z\in C$ assume $p\mapsto K_pz$ is continuous in this norm.

Suppose there are constants $M,\beta>0$ and $L\ge0$, independent of $p$, such that in the Euclidean operator norm

$$
\|e^{uB_p}S_p\|\le M e^{-\beta u},\qquad
\|e^{-uB_p}(I-S_p)\|\le M e^{-\beta u}\qquad (u\ge0),
$$

and $\|G_p(s,v)-G_p(s,w)\|\le L\|v-w\|$ for $s\ge0$ and $v,w\in V$. Assume

$$
\theta=\frac{2ML}{\beta}<1,\qquad \|K_p0\|_\infty\le (1-\theta)\delta\quad(p\in D),
$$

where $0$ denotes the zero curve. Then each $K_p$ maps $C$ into itself and satisfies

$$
\|K_pz-K_pw\|_\infty\le\theta\|z-w\|_\infty\qquad(z,w\in C).
$$

For each $p$ the graph equation has exactly one solution $z_p$ in $C$, and $p\mapsto z_p$ is continuous in the supremum norm.

## Depends on

- [Half-line integral equation for a stable graph](half-line-graph-equation.md)
- [Supremum norm on a set](../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): here the curves are bounded.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Uniform contraction family](../../../../Analysis/fixed-point-theory/banach-contraction-principle/one-step-and-mixed-composition-bounds.md)

## Proof depends on

- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Inner integral of the exponential kernel](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-exp-neg-mul-abs-sub.md)
- [Integrability of a decaying exponential on a half-line](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integrability-of-a-decaying-exponential-on-a-half-line.md)
- [Completeness of bounded continuous maps into a closed Euclidean set](../../../../Topology/function-spaces/completeness-of-bounded-continuous-maps.md): use the ambient target $\mathbb R^n$ for $X$ and the closed ball $V$ for $C$.
- [Continuity from comparison at one fixed point](../../../../Analysis/fixed-point-theory/banach-contraction-principle/continuity-from-comparison-at-one-fixed-point.md): use the same contraction constant throughout $D$.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in Mathematics 140 (2012), author's preliminary version, [§9.2, proof of Theorem 9.3, (9.17) and the following kernel estimate, p. 258](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=269), for the factor $2ML/\beta$; [§9.4, proof of Theorem 9.18, pp. 273–274](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=284), for the ball estimate; [§9.4, Theorem 9.11, (9.40) and proof, pp. 268–269](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=279), for the parameter conclusion.
