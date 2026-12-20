# Interval coefficients from interior Green columns

Consider $Hf=-(pf')'+qf$ on a known finite interval $[L,R]$, in $L^2(dx)$ with ordinary Lebesgue measure. Both coefficients are real and smooth, $p>0$, and the finite Robin conditions are $pf'(L)=\alpha f(L)$ and $pf'(R)=-\beta f(R)$ with unknown real $\alpha,\beta$. Fix a known energy $E$ strictly below the first eigenvalue. Write $G(x,y)$ for the continuous kernel of $(H-E)^{-1}$. The source positions, spatial coordinate and normalization of the Green function are known. Smoothness on a closed interval means smooth extendibility across its endpoints; at a column's own source we distinguish its two smooth one-sided branches.

**Experiment 1: finitely many columns.** At distinct interior points $a=y_1<\cdots<y_m=b$, $m\ge2$, record $C_j(x)=G(x,y_j)$ for every $x$. The unknown coefficients are determined throughout $[a,b]$, but on each exterior interval the leading coefficient is free, subject only to positivity, smoothness and matching the recovered coefficient at the hull. Here is an exact data test, including intermediate columns and the exterior pieces:

1. Require real, strictly positive, continuous columns, smooth on either side of their own source. Put $U=C_m$ restricted to $[L,b]$, $V=C_1$ restricted to $[a,R]$. Require $U(a)=V(b)=h>0$.
2. Require $J=U'V-UV'>0$ on $[a,b]$, using the displayed branches at the ends. There recover

$$p=h/J,\qquad q=E+(pU')'/U=E+(pV')'/V.$$

3. For **every** measured source $y_j$ and all $x\in[L,R]$ require

$$C_j(x)=U(\min(x,y_j))V(\max(x,y_j))/h.$$

These tests are sufficient. All partners, that is, all systems $(p,q,\alpha,\beta)$ as above (with $E$ below their first eigenvalue) that produce the recorded columns, are obtained by extending the recovered $p$ to any smooth positive function on $[L,R]$, then setting $q=E+(pU')'/U$ on $[L,b]$ and $q=E+(pV')'/V$ on $[a,R]$. The Robin coefficients are necessarily $\alpha=p(L)U'(L)/U(L)$ and $\beta=-p(R)V'(R)/V(R)$. In particular, for realizable records (those produced by some such system) the columns at the two extremes already predict all the interior columns. For a single absolute column $C(x)=G(x,s)$ at an interior source $s$, the replacement for steps 1–3 is: $C$ is strictly positive and continuous, smooth on either side of $s$, with one-sided slopes $C'(s-)>C'(s+)$.

**Experiment 2: the diagonal and a normalized column.** Given a known interior $s$, measure $d(x)=G(x,x)$ and $w(x)=G(x,s)/G(s,s)$. This time both coefficients and both Robin conditions are determined on the **whole** interval. The exact range consists of smooth $d>0$ and positive continuous $w$, smooth on each side of $s$, with $w(s)=1$, for which

$$k(x)=\operatorname{sgn}(s-x)\left(2\frac{w'(x)}{w(x)}-\frac{d'(x)}{d(x)}\right),\quad x\ne s,$$

extends to one smooth, strictly positive function on $[L,R]$. Put $v=\sqrt d$. Then

$$p=1/(dk),\qquad q=E+(pv')'/v+1/(4pd^2),$$

$$\alpha=p(L)v'(L)/v(L)+1/(2d(L)),\qquad \beta=-p(R)v'(R)/v(R)+1/(2d(R)).$$

Neither the diagonal alone nor even one *absolute* rather than normalized column alone gives this global identification.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md), here with weight $r=1$ on $[L,R]$ and both boundary angles in $(0,\pi)$: $\alpha$ is the cotangent of the left angle and $\beta$ minus the cotangent of the right angle.
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md)

## Proof depends on

- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md)
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Boundary Wronskian of a separated Sturm–Liouville problem](boundary-wronskian.md)

## Expansion

A good expansion links:

- Form bound below the first eigenvalue: $Q(f)-E\|f\|_2^2\ge(E_0-E)\|f\|_2^2$ for every real function in the form domain, with $E_0$ the first eigenvalue.
- Picone identity for the shifted quadratic form, with a positive solution on each side of an interior point that satisfies both Robin conditions.
- Positivity certificate: such a positive piecewise solution with a positive jump of $pf'$ at the interior point puts $E$ below the first eigenvalue.
- Positivity of the Green kernel below the first eigenvalue: both boundary solutions are positive and their modified Wronskian is positive.
- Characterization of a Green column as the piecewise solution satisfying both conditions with a unit jump of $pf'$ at its source.
- Smooth positive extension to $[L,R]$ of a smooth positive function given near a closed subinterval.
- Recovery of the two boundary solutions from the diagonal $d$ and the function $k=1/(pd)$, in the form $\sqrt d\,e^{\pm\frac12\int_s^x k}$ up to constants.
- [Regular Sturm–Liouville equation](regular-equation.md)
- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)
- [Boundary Wronskian of a separated Sturm–Liouville problem](boundary-wronskian.md)
- [Eigenvalues as zeros of the boundary Wronskian](zeros-of-the-boundary-wronskian.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.6), printed pp. 217–218, for the Sturm–Liouville differential expression, used here with weight one.

The main result is derived here.
