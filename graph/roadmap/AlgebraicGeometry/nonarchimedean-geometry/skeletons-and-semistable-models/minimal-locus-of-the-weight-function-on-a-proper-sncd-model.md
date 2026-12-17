# Minimal locus of the weight function on a proper sncd-model

Let $R$ be a complete discrete valuation ring whose residue field has characteristic $0$, with fraction field $K$. Let $X$ be a connected smooth proper $K$-scheme, let $m\ge1$, let $\omega$ be a nonzero regular $m$-pluricanonical form on $X$ with [weight function](weight-function-of-a-pluricanonical-form.md) $\operatorname{wt}_\omega$, and let $\mathcal X$ be a proper [sncd-model](sncd-model-and-its-berkovich-skeleton.md) of $X$ with $\mathcal X_k=\sum_{i\in I}N_iE_i$. For $i\in I$ let $\mu_i-m$ be the multiplicity of $E_i$ in $\operatorname{div}_{\mathcal X}(\omega)$. Call a generic point $\xi$ of $\bigcap_{j\in J}E_j$, for a nonempty $J\subseteq I$, **$\omega$-essential** if $\mu_j/N_j=\min_{i\in I}\mu_i/N_i$ for every $j\in J$ and $\xi$ does not lie in the closure in $\mathcal X$ of the zero locus of $\omega$. Then

$$\inf\{\operatorname{wt}_\omega(x):x\in X^{\mathrm{an}}\text{ divisorial}\}=\min_{x\in X^{\mathrm{an}}}\operatorname{wt}_\omega(x)=\min_{i\in I}\frac{\mu_i}{N_i},$$

the first infimum being attained. The set of $x\in X^{\mathrm{an}}$ at which $\operatorname{wt}_\omega$ takes this minimum is the union of the open faces of $\operatorname{Sk}(\mathcal X)$ of the $\omega$-essential points, and it is a nonempty compact subset of $\operatorname{Sk}(\mathcal X)$. In particular this union of faces depends only on $X$ and $\omega$, and not on the proper sncd-model $\mathcal X$.

## Depends on

- [Sncd-model and its Berkovich skeleton](sncd-model-and-its-berkovich-skeleton.md)
- [Weight function of a pluricanonical form on the Berkovich analytification](weight-function-of-a-pluricanonical-form.md)

## Proof depends on

- [The weight function increases under retraction to an sncd skeleton](weight-function-increases-under-retraction-to-an-sncd-skeleton.md)

## Sources

- Mircea Mustață and Johannes Nicaise, *Weight functions on non-Archimedean analytic spaces and the Kontsevich–Soibelman skeleton*, Algebraic Geometry 2 (2015), no. 3, 365–404 ([doi:10.14231/AG-2015-016](https://doi.org/10.14231/AG-2015-016)), §4.7.4 and Theorem 4.7.5, pp. 391–392.
