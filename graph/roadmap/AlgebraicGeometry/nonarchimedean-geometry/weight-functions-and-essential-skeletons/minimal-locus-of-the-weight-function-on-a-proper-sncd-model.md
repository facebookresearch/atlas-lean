# Minimal locus of the weight function on a proper sncd-model

Let $R$ be a complete discrete valuation ring whose residue field has characteristic $0$, with fraction field $K$. Let $X$ be a connected smooth proper $K$-scheme, let $m\ge1$, let $\omega$ be a nonzero regular $m$-pluricanonical form on $X$ with [weight function](weight-function-of-a-pluricanonical-form.md) $\operatorname{wt}_\omega$, and let $\mathcal X$ be a proper [sncd-model](sncd-model-and-its-berkovich-skeleton.md) of $X$ with $\mathcal X_k=\sum_{i\in I}N_iE_i$. For $i\in I$ let $\mu_i-m$ be the multiplicity of $E_i$ in $\operatorname{div}_{\mathcal X}(\omega)$. Call a generic point $\xi$ of $\bigcap_{j\in J}E_j$, for a nonempty $J\subseteq I$, **$\omega$-essential** if $\mu_j/N_j=\min_{i\in I}\mu_i/N_i$ for every $j\in J$ and $\xi$ does not lie in the closure in $\mathcal X$ of the zero locus of $\omega$ in $X$. Then

$$\inf\{\operatorname{wt}_\omega(x):x\in X^{\mathrm{an}}\text{ divisorial}\}=\min_{x\in X^{\mathrm{an}}}\operatorname{wt}_\omega(x)=\min_{i\in I}\frac{\mu_i}{N_i},$$

the first infimum being attained. The set of $x\in X^{\mathrm{an}}$ at which $\operatorname{wt}_\omega$ takes this minimum is the union of the open faces of $\operatorname{Sk}(\mathcal X)$ of the $\omega$-essential points, and it is a nonempty compact subset of $\operatorname{Sk}(\mathcal X)$. Hence every proper sncd-model of $X$ yields the same subset of $X^{\mathrm{an}}$ here; it is determined by $X$ and $\omega$ alone.

## Depends on

- [Sncd-model and its Berkovich skeleton](sncd-model-and-its-berkovich-skeleton.md)
- [Weight of a pluricanonical form at a divisorial point](weight-of-a-pluricanonical-form-at-a-divisorial-point.md)
- [Weight function of a pluricanonical form on the Berkovich analytification](weight-function-of-a-pluricanonical-form.md)

## Proof depends on

- [Retraction to an sncd skeleton never increases the weight](weight-function-increases-under-retraction-to-an-sncd-skeleton.md)

## Expansion

- Prove that for every $x\in\operatorname{Sk}(\mathcal X)$, $\operatorname{wt}_{\mathcal X,\omega}(x)\ge\sum_{i\in I}\mu_iv_x(E_i)$, with equality if and only if $\operatorname{red}_{\mathcal X}(x)$ does not lie in the closure in $\mathcal X$ of the zero locus of $\omega$ on the generic fiber $X$; the orders of $\omega$ along the components $E_i$ are already counted in the $\mu_i$ (stated without proof in Mustață and Nicaise, 2015, proof of Theorem 4.7.5, p. 392).

## Sources

- Mircea Mustață and Johannes Nicaise, *Weight functions on non-Archimedean analytic spaces and the Kontsevich–Soibelman skeleton*, Algebraic Geometry 2 (2015), no. 3, 365–404 ([doi:10.14231/AG-2015-016](https://doi.org/10.14231/AG-2015-016)), §4.7.4 and Theorem 4.7.5 with its proof, pp. 391–392.
