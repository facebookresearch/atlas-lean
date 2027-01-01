# Projection of the Morse chain onto a real ball

Let $m\ge1$, let $N$ be a compact neighbourhood of $0$ in $\mathbb R^m$ and let $A,\phi$ be complex-valued analytic functions on a neighbourhood of $N$, with $\phi(0)=0$, $D\phi(0)=0$, $\operatorname{Re}\phi(x)>0$ on $N\setminus\{0\}$ and nonsingular Hessian at $0$. Write $S(y)=y_1^2+\cdots+y_m^2$. Let $\psi$ be a biholomorphic map from an open set $U\subset\mathbb C^m$ containing $0$ onto an open set $V\subset\mathbb C^m$ containing $N$ to which $A$ and $\phi$ extend holomorphically (the extensions are again written $A$ and $\phi$), with $\psi(0)=0$ and $\phi(\psi(y))=S(y)$ on $U$, as in the [holomorphic Morse normal form](holomorphic-morse-normal-form.md), and put $\tilde A(y)=A(\psi(y))\det D\psi(y)$ on $U$. Suppose that $U$ contains every point $\operatorname{Re}z+s\,i\operatorname{Im}z$ with $z\in\psi^{-1}(N)$ and $0\le s\le1$.

**Lemma.** There are $\varepsilon>0$ and a closed ball $\Delta\subset\mathbb R^m$ about $0$, with one of its two orientations, such that as $\lambda\to\infty$

$$
\int_N A(x)e^{-\lambda\phi(x)}\,dx=\int_\Delta\tilde A(y)e^{-\lambda S(y)}\,dy+O(e^{-\varepsilon\lambda}).
$$

## Depends on

- [Holomorphic Morse normal form](holomorphic-morse-normal-form.md)

## Proof depends on

- [Stokes’ theorem for a smooth manifold with boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Proof outline

First shrink $N$. Let $B\subset N$ be a small closed ball about $0$. The set $N\setminus\operatorname{int}B$ is compact and $\operatorname{Re}\phi$ is positive on it, so $\operatorname{Re}\phi>\varepsilon$ there for some $\varepsilon>0$, and replacing $N$ by $B$ changes the integral by $O(e^{-\varepsilon\lambda})$. The rest follows the source with the chain $C=\psi^{-1}(B)$, which has a smooth boundary. On $C$ the function $h(z)=\operatorname{Re}S(z)$ is positive except at $0$, and $h>\varepsilon$ on $\partial C$. The homotopy $(z,t)\mapsto\operatorname{Re}z+(1-t)i\operatorname{Im}z$ from the identity to the projection $\pi(z)=\operatorname{Re}z$ does not decrease $h$, so it gives a chain $D$ with $\partial D=C-\pi(C)+C'$, where $C'$ is supported on $\{h>\varepsilon\}$. Stokes' theorem applied to the closed holomorphic form $\tilde A(y)e^{-\lambda S(y)}\,dy$ moves the integral from $C$ to $\pi(C)$, with an error $O(e^{-\varepsilon\lambda})$ from $C'$. If $B$ is small enough, the projection is a diffeomorphism from the support of $C$ onto its image, so $\pi(C)$ is a ball $\Delta$ together with pieces on which $h$ is bounded away from zero, which contribute exponentially small terms.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024. Page numbers follow the linked authors' PDF. §5.3, proof of Theorem 5.2, printed pp. 139–140; Appendix A, Theorem A.24 (Stokes's Theorem), printed p. 475. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=139).
