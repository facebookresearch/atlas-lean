# Odot, neg and constants are functionally complete

This page asks which operations suffice to write every update function of a multivalued logical network whose variables take the $m+1$ values of $X_m$. The question is whether the Łukasiewicz operations $\odot$ and $\neg$, together with constant functions, are enough, as AND, OR and NOT are in the Boolean case.

**Setting.** Fix $m\ge1$ and $X_m=\{0,\tfrac1m,\dots,\tfrac{m-1}m,1\}$. On $X_m$ define

$$\neg x=1-x,\qquad x\oplus y=\min\{1,x+y\},\qquad x\odot y=\max\{0,x+y-1\},$$

which satisfy the De Morgan laws $x\odot y=\neg(\neg x\oplus\neg y)$ and $x\oplus y=\neg(\neg x\odot\neg y)$. The operations $\oplus,\odot$ are associative and commutative. For $m=1$ these are Boolean OR and AND. For $n\in\mathbb N$, a constant function is a map $X_m^n\to X_m$ that takes a single value $\frac cm$ with $c\in\{0,\dots,m\}$.

**Theorem.** Every function $f:X_m^n\to X_m$ is expressible in terms of $\odot$, $\neg$ and constant functions.

## Expansion

Functional completeness mirrors the Boolean disjunctive normal form. Indicator functions of single points of $X_m$ can be built from $\odot$, $\neg$ and constants. Here the powers $x^{k}=\max\{0,kx-(k-1)\}$, the $k$-fold $\odot$ product of $x$, act as sharpening thresholds. The operation $\oplus$ is obtained from $\odot$ and $\neg$ by De Morgan.

## Sources

- J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher, "Beyond Boolean networks: new tools for the steady state analysis of multivalued networks", *SIAM Journal on Applied Dynamical Systems* 25(1) (2026), 77–107, Theorem 11 (Section 2.1), <https://doi.org/10.1137/24m1657249> (preprint arXiv:2404.16760).
