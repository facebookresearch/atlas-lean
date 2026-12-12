# Takahashi-Imada and Chin Fourth-Order Path-Integral Factorizations

Adding the double-commutator correction $\frac{\epsilon^2}{24}[V,[T,V]]$, which is $\hbar^2\beta^2|\nabla V|^2/(24mP^2)$ for Schrödinger operators, to the potential in a symmetric Trotter factorization makes the partition-function error $O(P^{-4})$. Chin's positive-coefficient factorization is fourth order for the propagator itself.

Let $T$ and $V$ be self-adjoint operators on a finite-dimensional complex Hilbert space, let $H=T+V$, fix $\beta>0$, and for an integer $P\ge1$ put $\epsilon=\beta/P$. Define

$$
W_\epsilon=V+\frac{\epsilon^2}{24}[V,[T,V]],\qquad\widetilde V_\epsilon=V+\frac{\epsilon^2}{48}[V,[T,V]],
$$

and the one-slice operators

$$
S^{\mathrm{prim}}_\epsilon=e^{-\epsilon T/2}e^{-\epsilon V}e^{-\epsilon T/2},\qquad S^{\mathrm{TI}}_\epsilon=e^{-\epsilon T/2}e^{-\epsilon W_\epsilon}e^{-\epsilon T/2},
$$

$$
S^{\mathrm{C}}_\epsilon=e^{-\epsilon V/6}e^{-\epsilon T/2}e^{-2\epsilon\widetilde V_\epsilon/3}e^{-\epsilon T/2}e^{-\epsilon V/6}.
$$

Write $Z=\operatorname{Tr}e^{-\beta H}$ and $\langle X\rangle=Z^{-1}\operatorname{Tr}(e^{-\beta H}X)$. All $O(\cdot)$ terms below are as $P\to\infty$ with $\beta$, $T$ and $V$ fixed.

**Theorem.** (a) *Primitive factorization.*

$$
\operatorname{Tr}(S^{\mathrm{prim}}_\epsilon)^P=Z\Bigl(1+\frac{\beta^3}{24P^2}\langle[V,[T,V]]\rangle+O(P^{-4})\Bigr).
$$

(b) *Takahashi-Imada.* $\operatorname{Tr}(S^{\mathrm{TI}}_\epsilon)^P=Z\bigl(1+O(P^{-4})\bigr)$, while in general $(S^{\mathrm{TI}}_\epsilon)^P-e^{-\beta H}$ is only $O(P^{-2})$ in operator norm. The same holds with the factors ordered $e^{-\epsilon W_\epsilon/2}e^{-\epsilon T}e^{-\epsilon W_\epsilon/2}$.

(c) *Chin.* $S^{\mathrm{C}}_\epsilon=e^{-\epsilon H}+O(\epsilon^5)$, hence $\|(S^{\mathrm{C}}_\epsilon)^P-e^{-\beta H}\|=O(P^{-4})$. All exponents in $S^{\mathrm{C}}_\epsilon$ carry positive coefficients times $T$, $V$ or $\widetilde V_\epsilon$.

(d) *Schrödinger case.* For $T=-\frac{\hbar^2}{2m}\Delta$ and a multiplication operator $V$ on $\mathbb{R}^d$ one has $[V,[T,V]]=\frac{\hbar^2}{m}|\nabla V|^2$. So $W_\epsilon=V+\frac{\hbar^2\beta^2}{24mP^2}|\nabla V|^2$ and $\widetilde V_\epsilon=V+\frac{\hbar^2\beta^2}{48mP^2}|\nabla V|^2$, and (a)-(c) hold for this $H$ whenever the commutator expansions used in the proof are valid in trace norm. In particular the primitive approximation overestimates $Z$ at order $P^{-2}$ unless $\nabla V\equiv0$.

## Context

Higher-order factorizations reduce the number of imaginary-time slices needed in path-integral simulations of nuclear quantum effects. The Sheng-Suzuki theorem forbids fourth-order splittings of $e^{-\epsilon(T+V)}$ into exponentials of $T$ and $V$ with only positive coefficients, and the double commutator is the ingredient that circumvents this barrier.

## Depends on

None.

## Proof depends on

None.

## Expansion

The symmetric Baker-Campbell-Hausdorff formula gives $\log(e^{X/2}e^Ye^{X/2})=X+Y-\frac1{24}[X,[X,Y]]+\frac1{12}[Y,[Y,X]]+O(5)$. With $X=-\epsilon T$ and $Y=-\epsilon W_\epsilon$ this yields $S^{\mathrm{TI}}_\epsilon=e^{-\epsilon(H+\epsilon^2K+O(\epsilon^4))}$ with $K=-\frac1{24}[H,[T,V]]$, a commutator with $H$. Duhamel's formula and cyclicity give $\operatorname{Tr}e^{-\beta(H+\epsilon^2K)}=Z-\beta\epsilon^2\operatorname{Tr}(e^{-\beta H}K)+O(\epsilon^4)$, and the middle term vanishes because $\operatorname{Tr}(e^{-\beta H}[H,X])=0$. The same computation with $W_\epsilon$ replaced by $V$ gives $K\equiv-\frac1{24}[V,[T,V]]$ modulo commutators with $H$, hence (a). For (c), apply the symmetric formula twice, to the inner and then the outer splitting: the $[A,[A,B]]$ terms cancel and the $[B,[A,B]]$ coefficient vanishes exactly for the weight $1/48$. Prerequisites: the symmetric BCH expansion to third order with remainder, Duhamel's perturbation formula, and, for (d), trace-class and domain estimates for Schrödinger semigroups with smooth confining potentials.

## Sources

- M. Takahashi, M. Imada, Monte Carlo calculation of quantum systems. II. Higher order correction, J. Phys. Soc. Jpn. 53 (1984) 3765-3769. [doi:10.1143/JPSJ.53.3765](https://doi.org/10.1143/JPSJ.53.3765)
- S. A. Chin, Symplectic integrators from composite operator factorizations, Phys. Lett. A 226 (1997) 344-348. [doi:10.1016/S0375-9601(97)00003-0](https://doi.org/10.1016/S0375-9601%2897%2900003-0)
