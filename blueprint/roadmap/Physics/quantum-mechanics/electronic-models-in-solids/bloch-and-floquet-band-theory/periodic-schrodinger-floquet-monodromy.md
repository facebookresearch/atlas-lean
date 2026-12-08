# Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation

For a one-dimensional periodic Schrödinger equation with period `$a > 0$`, the Floquet monodromy matrix `$M(E) \in \mathrm{SL}(2,\mathbb{R})$` maps Cauchy data across one period and its trace `$\Delta(E) = \operatorname{tr} M(E)$` is the Floquet discriminant.

Let `$\hbar > 0$`, `$m > 0$`, and `$a > 0$`, and let `$V \in L^1_{\mathrm{loc}}(\mathbb{R};\mathbb{R})$` be real-valued and `$a$`-periodic (`$V(x + a) = V(x)$` almost everywhere). For any real energy parameter `$E \in \mathbb{R}$`, consider the one-dimensional time-independent Schrödinger equation (Hill equation)

$$
-\frac{\hbar^2}{2m}\psi''(x) + V(x)\psi(x) = E\psi(x), \qquad x \in \mathbb{R},
$$

understood in the Carathéodory sense for `$\psi \in W^{2,1}_{\mathrm{loc}}(\mathbb{R};\mathbb{C})$`, using its continuously differentiable representative: `$\psi$` and `$\psi'$` are absolutely continuous on every compact interval, `$\psi''$` is locally integrable, and the differential equation holds almost everywhere. Let `$\phi_1(\cdot; E)$` and `$\phi_2(\cdot; E)$` be the unique real solutions satisfying the canonical initial data

$$
\phi_1(0; E) = 1, \quad \phi_1'(0; E) = 0, \qquad \phi_2(0; E) = 0, \quad \phi_2'(0; E) = 1.
$$

The **Floquet monodromy matrix** across one lattice period `$a$` is

$$
M(E) = \begin{pmatrix} \phi_1(a; E) & \phi_2(a; E) \\ \phi_1'(a; E) & \phi_2'(a; E) \end{pmatrix},
$$

and the **Floquet discriminant** (Hill discriminant) is its trace

$$
\Delta(E) = \operatorname{tr} M(E) = \phi_1(a; E) + \phi_2'(a; E).
$$

Because the equation has no first-derivative term, the Wronskian `$W = \phi_1\phi_2' - \phi_1'\phi_2$` is constant and equals `$1$`, so `$\det M(E) = 1$` and `$M(E) \in \mathrm{SL}(2,\mathbb{R})$` for every `$E \in \mathbb{R}$`. The same unimodular one-period transfer matrix `$M(E) \in \mathrm{SL}(2,\mathbb{R})$` and trace `$\Delta(E) = \operatorname{tr} M(E)$` are defined for any `$a$`-periodic real self-adjoint point-interaction problem whose one-sided Cauchy data at `$x = na^-$` evolve by a real matrix of determinant `$1$`, with a locally finite interaction set `$D$` satisfying `$x+a\in D \iff x\in D$` and connected matching conditions `$Y(x^+)=J(x)Y(x^-)$`, where `$J(x)\in\mathrm{SL}(2,\mathbb{R})$` and `$J(x+a)=J(x)$` for `$x\in D$`. Shifting the base point from `$0$` to `$x_0$` conjugates `$M(E)$` in `$\mathrm{SL}(2,\mathbb{R})$`, leaving `$\Delta(E)$` independent of `$x_0$`.

More precisely, at each fixed real energy the defining object is the pair of functions `$x_0\mapsto M_{x_0}(E)$` and `$x_0\mapsto\Delta_{x_0}(E)$`, with `$M_0(E)=M(E)$` and `$\Delta_0(E)=\Delta(E)$`. Its defining conditions require a real special-linear Cauchy evolution `$T(x,y;E)$` satisfying `$T(x,x;E)=I$`, `$T(x,y;E)T(y,z;E)=T(x,z;E)$`, and `$T(x+a,y+a;E)=T(x,y;E)$`. For every real or complex initial Cauchy vector at every `$y\in\mathbb{R}$`, there is a unique solution with that vector, and its Cauchy data satisfy `$Y(x)=T(x,y;E)Y(y)$`.

For point interactions, `$Y(x)$` denotes the left-limit representative. It is absolutely continuous on compact intervals disjoint from `$D$`, satisfies `$Y'(x)=(Y_2(x),\frac{2m}{\hbar^2}(V(x)-E)Y_1(x))$` almost everywhere away from `$D$`, has locally integrable right-hand side, and obeys the stated matching conditions. The ordinary equation is the case `$D=\varnothing$`, with Cauchy vector `$Y(x)=(\psi(x),\psi'(x))$`.

The defining formulas at any base point are `$M_{x_0}(E)=T(x_0+a,x_0;E)$` and `$\Delta_{x_0}(E)=\operatorname{tr}M_{x_0}(E)$`. They satisfy
$$
M_{x_0}(E)=T(x_0,0;E)M_0(E)T(x_0,0;E)^{-1},
\qquad
\Delta_{x_0}(E)=\Delta_0(E).
$$
For every integer `$n$`, the one-sided Cauchy data satisfy `$Y((n+1)a^-)=M_0(E)Y(na^-)$`.

## Expansion

Verify Carathéodory existence and uniqueness for the equivalent first-order linear system with locally integrable coefficients, deduce $W' = 0$ almost everywhere hence $\det M(E) = 1$, and establish conjugation invariance under translating the base point $x_0$.

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators* (Academic Press, 1978), Section XIII.16, pp. 279–294.
- M. S. P. Eastham, *The Spectral Theory of Periodic Differential Equations* (Scottish Academic Press, 1973), Chapters 1–2.
- G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (AMS Graduate Studies in Mathematics 157, 2014), [AMS page](https://bookstore.ams.org/gsm-157).
