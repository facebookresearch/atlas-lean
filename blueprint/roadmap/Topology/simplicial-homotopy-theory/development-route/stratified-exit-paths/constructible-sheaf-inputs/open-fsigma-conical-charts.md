# Open Fσ conical charts

Let $X\to P$ be a conically stratified paracompact space. For each $x\in X_p$ and each open neighbourhood $O$ of $x$, there is an open neighbourhood $V\subseteq O$ of $x$, a countable union of closed subsets of $X$, with a stratified homeomorphism $V\simeq Z\times C(Y)$, for some $P_{>p}$-stratified $Y$. The vertex section $Z$ corresponds to $V\cap X_p$. In particular, these charts form a basis, and they are themselves paracompact. There is no chain condition or compactness requirement on the link.

## Depends on

- [Conical stratification](../conical-stratification.md)

## Proof

Take an open conical chart $U$ of $x$, writing its vertex base as $Z'$. By the open $F_\sigma$ basis of a paracompact space, choose a continuous $\lambda\colon X\to[0,1]$ with $U_0=\{\lambda>0\}$ containing $x$ and contained in $U\cap O$. This open $F_\sigma$ subspace is paracompact. The portion $Z_0$ of the vertex section in $U_0$ is closed in $U_0$, hence paracompact. Over $Z_0$, use a radial neighbourhood $V_f$ inside $U_0$.

Shrink $f(z)$ to $\min(f(z),\lambda(z,*))$. Its extension $f_0$ by zero to $Z'$ is continuous: it is dominated by the continuous nonnegative function $z\mapsto\lambda(z,*)$, which is zero off $Z_0$. On $U_0$ the radial coordinate $\rho$ (zero on the vertex) and vertex projection are continuous. Thus $V_f$ is the positive set of $f_0(z)-\rho$, a countable union of closed subsets in $U_0$. As $U_0$ is $F_\sigma$ in $X$, so is $V_f$. Radial rescaling gives the asserted chart. Its paracompactness again follows from the open $F_\sigma$ criterion.

## Proof depends on

- [Radial neighbourhoods of a cone vertex section](radial-cone-neighbourhoods.md)

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Lemma A.5.16. Starting with $U\cap O$ in the open-set shrink gives the basis version.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Proposition 7.1.1.1 and Remark 7.1.1.2, for cozero neighbourhoods, the open $F_\sigma$ basis and paracompactness of its members. Here paracompact spaces use the Hausdorff convention of that section.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Lemma 7.1.5.7, proof pp. 706–707, for the weighted neighbourhood bound, and Proposition 7.1.1.1 and Remark 7.1.1.2 for the cozero argument: a positive set of a continuous real-valued function is open Fσ, as used on the smaller paracompact open subspace.
