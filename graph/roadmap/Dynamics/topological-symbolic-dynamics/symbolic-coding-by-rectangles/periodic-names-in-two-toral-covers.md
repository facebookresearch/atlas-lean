# Periodic names in two toral covers

Consider the periodic counts for two hyperbolic automorphisms of $\mathbb T^2$ and the transition matrices of their rectangle covers.

**Three rectangles for $A=\begin{pmatrix}1&1\\1&0\end{pmatrix}$.** Let $f=f_A$ be the induced automorphism of $\mathbb T^2$ and $\gamma=(1+\sqrt5)/2$. The cover in TD 3, Exercise 1(a), divides $\mathbb T^2$ into three closed rectangles $R_1,R_2,R_3$, bounded by pieces of the stable and unstable manifolds of the origin, with disjoint interiors. Its transition matrix, with $t_{ij}=1$ exactly when $f(\mathring R_i)\cap\mathring R_j\ne\emptyset$, is

$$t=\begin{pmatrix}0&1&0\\1&0&1\\1&1&0\end{pmatrix},$$

with eigenvalues $-1$, $\gamma$ and $-1/\gamma$. Write $(\Sigma_t,\sigma_t)$ for the two-sided shift with transition matrix $t$. For every $n\ge1$,

$$\operatorname{card}\operatorname{Fix}(f^n)=\lvert\det(I_2-A^n)\rvert=(\gamma^n-1)\Bigl(1-\bigl(-\tfrac1\gamma\bigr)^n\Bigr),\qquad \operatorname{card}\operatorname{Fix}(f^n)-1=\operatorname{card}\operatorname{Fix}(\sigma_t^n)-2(-1)^n-2.$$

The Artin–Mazur zeta functions $\zeta_h(z)=\exp\bigl(\sum_{n\ge1}\operatorname{card}\operatorname{Fix}(h^n)\,z^n/n\bigr)$ are, for $|z|<1/\gamma$,

$$\zeta_{\sigma_t}(z)=\frac{\gamma}{(1-\gamma z)(\gamma+z)(1+z)},\qquad \zeta_f(z)=\frac{\gamma(1+z)(1-z)}{(1-\gamma z)(\gamma+z)}.$$

**Five rectangles for $M=\begin{pmatrix}2&1\\1&1\end{pmatrix}$.** Let $f_M$ be the induced automorphism of $\mathbb T^2$. Benoist and Paulin (§12.3) cut $\mathbb T^2$ into two rectangles $S_0,S_1$ with sides parallel to the stable and unstable lines and on their projections, and take for $R_1,\dots,R_5$ the closed rectangles whose interiors are the connected components of the sets $f_M^{-1}(\mathring S_i)\cap\mathring S_j$. These rectangles are not small. For a rectangle $R$ and a point $x\in R$, write $W^s_R(x)$ and $W^u_R(x)$ for the stable and unstable leaves of $x$ in $R$ (Benoist and Paulin, §12.2). They satisfy a modified Markov condition: if $x\in\mathring R_\alpha$ and $f_M(x)\in\mathring R_\beta$, then $f_M(W^s_{R_\alpha}(x))=W^s_{R_\beta}(f_M(x))\cap f_M(R_\alpha)$ and $W^u_{R_\beta}(f_M(x))=f_M(W^u_{R_\alpha}(x))\cap R_\beta$. Here $S_0$ is the projection of the rectangle of $\mathbb R^2$ with sides on the lines $(1,1)+E^s$, $(1,1)+E^u$, $E^u$, $(0,1)+E^s$, and $S_1$ that of the rectangle with sides on $E^s$, $E^u$, $(1,0)+E^u$, $(1,1)+E^s$, where $E^s,E^u$ are the stable and unstable lines of $M$; the rectangles are numbered so that $f_M^{-1}(\mathring S_0)\cap\mathring S_0=\mathring R_5$, $f_M^{-1}(\mathring S_0)\cap\mathring S_1=\mathring R_3$, $f_M^{-1}(\mathring S_1)\cap\mathring S_0=\mathring R_4$ and $f_M^{-1}(\mathring S_1)\cap\mathring S_1=\mathring R_1\cup\mathring R_2$. The incidence matrix, with $A'_{\alpha\beta}=1$ exactly when $f_M(\mathring R_\alpha)\cap\mathring R_\beta\ne\emptyset$, is

$$A'=\begin{pmatrix}1&1&1&0&0\\1&1&1&0&0\\0&0&0&1&1\\1&1&1&0&0\\0&0&0&1&1\end{pmatrix}.$$

For every $n\ge1$, the number of points of $\mathbb T^2$ fixed by $f_M^n$ is $k^{2n}+k^{-2n}-2$, where $k$ is the golden ratio.

## Expansion

Compare the two transition matrices, their fixed-word counts, and the periodic points of the two toral maps. Keep the coding of large rectangles distinct from the small-diameter uniqueness theorem.

## Depends on

- [Torus](../../ergodic-theory/lax-approximation-theorem/torus.md)
- [Full shift space](../full-shift-and-cellular-automata/full-shift-space.md)
- [Unit shift](../full-shift-and-cellular-automata/unit-shift.md)
- [Subshifts of finite type on a finitely generated group](../decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)

## Proof depends on

- [Baire category theorem for completely pseudometrizable spaces](../../../Topology/general-topology/baire-category-theorem.md)
- [Smith normal form with a divisibility chain](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/exists-smith-normal-form-dvd-chain.md)

## Sources

- Université Paris-Saclay (Orsay), *Dynamical Systems 2026*, [TD 3: Hyperbolic maps, symbolic dynamics and zeta-functions](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD03_2026.pdf), Exercise 1(a–d), p. 1, with [solutions](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD03_2026_corr.pdf), pp. 1–2: the three-rectangle coding for $A$, its transition matrix and eigenvalues, the periodic counts and the two zeta functions.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §12.3, pp. 135–138, for the five rectangles, the modified condition and the incidence matrix (p. 138); exercises E.12.66 and E.12.67, p. 142, for the modified coding question and the count of fixed points of $f_M^n$.
