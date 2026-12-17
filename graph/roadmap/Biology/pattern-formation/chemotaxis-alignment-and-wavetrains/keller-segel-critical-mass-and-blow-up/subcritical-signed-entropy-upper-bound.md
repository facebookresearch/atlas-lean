# Subcritical signed-entropy bound assuming log-HLS

Let $T>0$ and $\chi>0$. Let $u\in C([0,T];L^1(\mathbb R^2))$ be a nonnegative solution of the whole-plane parabolic–elliptic Keller–Segel system with conserved mass $M$, initial density $u_0=u(0,\cdot)$, and chemoattractant $c$ given by the logarithmic Newton potential of $u$. Assume $0<M<8\pi/\chi$ and $\int_{\mathbb R^2}(1+|x|^2+|\log u_0|)u_0\,dx<\infty$. Suppose $u(1+|x|^2)$ and $u\log u$ belong to $L^\infty(0,T;L^1(\mathbb R^2))$, $\nabla\sqrt u\in L^1(0,T;L^2(\mathbb R^2))$, and both $\nabla c$ and $(t,x)\mapsto\int_{\mathbb R^2}\frac{1+|x|}{|x-y|}u(t,y)\,dy$ are essentially bounded on $(0,T)\times\mathbb R^2$. Use natural logarithms and set $0\log 0=0$ and $0|\log 0|=0$. Write $\theta=\chi M/(8\pi)$ and $C(M)=M(1+\log\pi-\log M)$. Assume explicitly that for almost every $t\in(0,T)$ the logarithmic interaction integral is finite and the density satisfies

$$
\int_{\mathbb R^2}u(t,x)\log u(t,x)\,dx+\frac{2}{M}\iint_{\mathbb R^2\times\mathbb R^2}u(t,x)u(t,y)\log|x-y|\,dx\,dy\ge -C(M).
$$

With $\mathcal F$ denoting the Keller–Segel free energy, it follows that for almost every $t\in(0,T)$,

$$
\int_{\mathbb R^2}u(t,x)\log u(t,x)\,dx\le\frac{\mathcal F[u_0]+\theta C(M)}{1-\theta}.
$$

## Depends on

- [Plane](plane.md)
- [Mass](mass.md)
- [Two-dimensional parabolic–elliptic Patlak–Keller–Segel system](two-dimensional-parabolic-elliptic-keller-segel-system.md)
- [Newton Potential](newton-potential.md)
- [Grad](grad.md)
- [Free Energy](free-energy.md)

## Proof depends on

- [Mass conservation and free-energy dissipation in Keller–Segel](keller-segel-mass-conservation-and-free-energy.md)

## Sources

- A. Blanchet, J. Dolbeault, and B. Perthame, "Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties of the solutions", Electronic Journal of Differential Equations 2006(44) (2006), 1–33, Lemma 2.5(i), upper-bound proof applying (2.6), p. 8. https://ejde.math.txstate.edu/Volumes/2006/44/blanchet.pdf
