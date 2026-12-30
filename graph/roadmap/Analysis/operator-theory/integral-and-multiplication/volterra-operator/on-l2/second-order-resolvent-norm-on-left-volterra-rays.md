# Second-order norm asymptotics for the Volterra inverse on left half-plane rays

On complex $L^2(0,1)$ let $(Vf)(x)=\int_0^x f(y)\,dy$ and $R(z)=(I-zV)^{-1}$. Take real $c<0$ and $d$ with $c^2+d^2=1$ and write $z=r(c+id)$, $r>0$. On the negative real axis $\|R(-r)\|=1$ for every $r$. For each fixed oblique ray ($d\ne0$),

$$
 1<\|R(r(c+id))\|<\frac1{|c|},\qquad
 \lim_{r\to\infty}r^2\!\left(\frac1{|c|}-\|R(r(c+id))\|\right)=\frac{\pi^2d^4}{2|c|^3}.
$$

In particular the limiting norm depends on the direction, and the finite-radius norm approaches it strictly from below. These are fixed-ray limits, not estimates uniform up to the imaginary axis.

## Depends on

- [Singular system of Volterra integration on an interval](singular-system-on-an-interval.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Duhamel's formula (variation of constants)](../../../../ordinary-differential-equations/duhamel-variation-of-constants.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Trace characterization of W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md)
- [Wirtinger's inequality on an interval, with a continuous derivative within the interval](../../../../inequalities/wirtinger-inequality-icc.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=100), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.4, Problem 2.20, printed p. 88, for the setting used here: the derivative on $L^2(0,1)$ with zero value at the left endpoint, the inverse of the integration operator $V$. Computing its resolvent is posed there as an exercise. The main result is derived here.

## Expansion

A good expansion links:

- The variational formula for the norm: $\|R(z)\|^{-2}$ is the infimum of $\|u'-zu\|^2/\|u'\|^2$ over nonzero absolutely continuous $u$ on $[0,1]$ with $u(0)=0$ and $u'\in L^2(0,1)$.
- The completed-square identity $\|u'-zu\|^2-c^2\|u'\|^2=\|du'-iru\|^2+r|c|\,|u(1)|^2$ for such $u$.
- Completeness of the Fourier sine system $\sqrt{2/L}\sin(n\pi x/L)$, $n\ge1$, in $L^2(0,L)$.
- Wirtinger's inequality $\int_0^L|w|^2\le(L/\pi)^2\int_0^L|w'|^2$ for complex absolutely continuous $w$ with $w(0)=w(L)=0$ and $w'\in L^2(0,L)$, extending [Wirtinger's inequality on an interval, with a continuous derivative within the interval](../../../../inequalities/wirtinger-inequality-icc.md).
- The two-sided finite-radius bounds $d^2\lambda_r/(r+\sqrt{\lambda_r})^2\le\|R(z)\|^{-2}-c^2\le d^2\pi^2/(\pi^2+r^2/d^2)$ on an oblique ray, with $\lambda_r=d^2\pi^2/(1+d^2/(r|c|))^2$.
