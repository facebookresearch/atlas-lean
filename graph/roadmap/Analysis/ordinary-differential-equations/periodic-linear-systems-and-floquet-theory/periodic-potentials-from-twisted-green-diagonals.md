# Periodic potentials from twisted Green diagonals

Fix a cell length $L>0$ and a real energy $E$. For a real continuous $L$-periodic potential $q$, let $H_\theta=-d^2/dx^2+q$ on $L^2(0,L;dx)$ with domain the functions $u\in H^2(0,L)$ satisfying the twist $u(L)=e^{i\theta}u(0)$, $u'(L)=e^{i\theta}u'(0)$. Assume throughout that $E<\lambda_0(q)$, the bottom of the **periodic** problem ($\theta=0$): here $\lambda_0(q)$ is the infimum of $\int_0^L(|u'|^2+q|u|^2)\,dx\big/\int_0^L|u|^2\,dx$ over nonzero $u\in H^1(0,L)$ with $u(L)=u(0)$. This is assumed, not merely that $E$ is in one twisted resolvent set. The measured function $g(x)$ is the diagonal of the continuous kernel of $(H_\theta-E)^{-1}$ relative to ordinary $dx$; its absolute scale and spatial coordinate are known.

**Known twist.** The exact range is the set of strictly positive real $C^2$, $L$-periodic functions $g$ for which

$$J=\int_0^L\frac{dx}{2g(x)}>1-\cos\theta.$$

There is a unique $\gamma>0$ satisfying

$$J=\gamma\frac{\cosh\gamma-\cos\theta}{\sinh\gamma}.$$

The Floquet multipliers at $E$ are $e^{\pm\gamma}$, so the positive exponent *per unit length* is $\gamma/L$. Set $k=\gamma/J$, $a=g/k$ and $h(x)=\int_0^x (2a(t))^{-1}dt$ on the line. There is exactly one potential for these data:

$$q(x)=E+\frac{(\sqrt g)''(x)}{\sqrt{g(x)}}+\frac{k^2}{4g(x)^2}.$$

In fact at this energy the full kernel for **any** phase $\alpha$ is determined. For $0\le x,y\le L$ it is

$$K_\alpha(x,y)=\sqrt{a(x)a(y)}\sum_{j\in\mathbb Z}e^{ij\alpha}\exp\!\big(-|h(x)-h(y)-j\gamma|\big).$$

**Unknown twist.** For one positive $C^2$ periodic record, all partners are given by the same formula, one potential for each $c\in[-1,1]$ with $1-c<J$, using $c$ in place of $\cos\theta$. Distinct admissible $c$ give distinct potentials. The phases for a given $c$ differ only by sign modulo $2\pi$.

Two labeled diagonals $g_0,g_1$, taken at the same energy for multipliers $e^{i\theta}$ and $-e^{i\theta}$ (phases $\theta,\theta+\pi$), resolve that continuous ambiguity. Require that both profiles be strictly positive and $C^2$ periodic and that their ratio be constant. Write $J_i=\int_0^L(2g_i)^{-1}dx$. The remaining necessary and sufficient conditions are

$$\frac{J_0+J_1}{2}>1,\qquad |c|\le1,\quad c=\frac{(J_1-J_0)\sinh\gamma}{2\gamma},\qquad \gamma\coth\gamma=\frac{J_0+J_1}{2},\quad \gamma>0.$$

The first condition makes the last equation uniquely solvable. Then $\cos\theta=c$, and $g_0$ gives $q$ with $k=\gamma/J_0$. For identical profiles the test reduces to $J_0>1$ and $c=0$. No pair of these diagonal measurements distinguishes $\theta$ from $-\theta$; for $c=\pm1$ these are already the same phase modulo $2\pi$.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Diagonal value of a two-solution Green kernel](../sturm-liouville-dirichlet-problem/two-solution-green-kernels-on-the-line/kernel-self.md)
- [Representation of a densely defined closed nonnegative form](../../operator-theory/spectral-theory/closed-nonnegative-form-representation.md)
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Shift invariance of the principal matrix solution of a periodic linear system](principal-matrix-solution-of-a-periodic-system-is-shift-invariant.md)
- [Derivative jump of the Green kernel at the diagonal](../sturm-liouville-dirichlet-problem/two-solution-green-kernels-on-the-line/deriv-within-kernel-jump.md)
- [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Expansion

A good expansion links:

- definition pages for the complex Sobolev spaces $H^1(0,L)$ and $H^2(0,L)$ on an interval (the real-valued [Sobolev space $H^1(U)$](../../partial-differential-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md) has a page);
- for $f\in H^1(0,L)$, also $|f|\in H^1(0,L)$, with $\big||f|'\big|\le|f'|$ almost everywhere;
- integration by parts for absolutely continuous functions on $[0,L]$;
- [Liouville's formula for the principal matrix solution](../linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md), giving constant Wronskians and a monodromy of determinant one.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=236), §9.2, Lemma 9.7, (9.27)–(9.28), printed p. 224, for the resolvent of a Sturm–Liouville operator as an integral operator whose kernel relative to $dx$ is built from two solutions and their Wronskian (there for separated boundary conditions); the Green kernel and its diagonal here follow that convention. The main result is derived here.
