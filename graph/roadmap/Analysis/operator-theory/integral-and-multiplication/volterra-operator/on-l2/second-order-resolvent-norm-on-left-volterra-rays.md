# Second-order norm asymptotics for the Volterra inverse on left half-plane rays

On complex $L^2(0,1)$ let $(Vf)(x)=\int_0^x f(y)\,dy$ and $R(z)=(I-zV)^{-1}$. Take real $c<0$ and $d$ with $c^2+d^2=1$ and write $z=r(c+id)$, $r>0$. On the negative real axis $\|R(-r)\|=1$ for every $r$. For each fixed oblique ray ($d\ne0$),

$$
 1<\|R(r(c+id))\|<\frac1{|c|},\qquad
 \lim_{r\to\infty}r^2\!\left(\frac1{|c|}-\|R(r(c+id))\|\right)=\frac{\pi^2d^4}{2|c|^3}.
$$

In particular the limiting norm depends on the direction, and the finite-radius norm approaches it strictly from below. These are fixed-ray limits, not estimates uniform up to the imaginary axis. Here the inverse being measured is $I+z(D-zI)^{-1}$ for the left-endpoint derivative $D$, **not** $(D-zI)^{-1}$ itself.

## Depends on

- [Singular system of Volterra integration on an interval](singular-system-on-an-interval.md): $V$ is integration with a fixed zero left endpoint in the Hilbert norm, not integration on continuous functions in the supremum norm.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md): $\|R(z)\|$ measures the ratio of output to input $L^2$ norms. The derivative $Du=u^\prime$ below has domain $\{u\in H^1(0,1):u(0)=0\}$; it has no right-end condition.

## Proof depends on

- [Duhamel's formula (variation of constants)](../../../../ordinary-differential-equations/duhamel-variation-of-constants.md): for $f\in L^2$ the equation $u^\prime-zu=f$ with $u(0)=0$ has the unique solution $u(x)=\int_0^x e^{z(x-y)}f(y)\,dy$, by the integrating factor. The bounded kernel on the triangle gives $u\in L^2$ and $u^\prime=f+zu\in L^2$. Conversely every such $u$ occurs. Since $V u^\prime=u$, $R(z)f=u^\prime=f+z(D-zI)^{-1}f$; injectivity also follows by applying the same equation to $u=Vg$ if $(I-zV)g=0$. Thus $\|R(z)\|^{-2}$ is the infimum of $\|u^\prime-zu\|_2^2/\|u^\prime\|_2^2$ over nonzero admissible $u$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): expand the squared norms and use $2\operatorname{Re}\int \bar u u^\prime=|u(1)|^2$, since $u(0)=0$. The exact difference is $\|u^\prime-zu\|^2-c^2\|u^\prime\|^2=\|d u^\prime-ir u\|^2+r|c|\,|u(1)|^2$. For $d=0$ the quotient is at least one. Taking $u(x)=e^{ikx}\sin(\pi x)$ with $k\to\infty$ makes the extra $r^2\|u\|^2/\|u^\prime\|^2$ tend to zero and the endpoint term vanish, giving the negative-axis assertion. For $d\ne0$ write $u=e^{irx/d}v$ and put $B(v)=d^2\|v^\prime\|^2+r|c|\,|v(1)|^2$. After substitution $\|R(z)\|^{-2}-c^2$ is the infimum of $B(v)/\|v^\prime+irv/d\|^2$ with $v(0)=0$.
- [Trace characterization of W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md): extend $v$ beyond $1$ to zero linearly over a segment of length $\ell=d^2/(r|c|)$. The extension is continuous, absolutely continuous on the joined interval, and its derivative is square integrable; it vanishes at both ends, so belongs to $H^1_0(0,1+\ell)$. The added derivative energy is exactly $|v(1)|^2/\ell$, so $B(v)$ equals $d^2$ times the derivative energy of the entire extension.
- [Wirtinger's inequality on an interval, with a continuous derivative within the interval](../../../../inequalities/wirtinger-inequality-icc.md): Wirtinger’s inequality for zero endpoint values gives $B(v)\ge\lambda_r\|v\|^2$, where $\lambda_r=d^2\pi^2/(1+\ell)^2$: the extension has at least the original squared norm. Apply the real smooth inequality to real and imaginary parts and pass in $H^1$ using the defining compactly supported smooth approximants of $H^1_0$ ([zero-boundary Sobolev space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)). Now $\|v^\prime+irv/d\|\le\sqrt{B(v)}(1+r/\sqrt{\lambda_r})/|d|$. For an upper test take $v(x)=\sin(\pi x)$; the endpoint term vanishes and the real derivative and imaginary modulation have zero real cross term. Consequently

$$
 \frac{d^2\lambda_r}{(r+\sqrt{\lambda_r})^2}\ \le\ \|R(z)\|^{-2}-c^2\ \le\ \frac{d^2\pi^2}{\pi^2+r^2/d^2}.
$$

The lower bound is positive and the upper bound is strictly less than $d^2$, giving both strict norm inequalities. Multiplying by $r^2$ squeezes the difference to $\pi^2 d^4$, since $\lambda_r\to d^2\pi^2$. Finally the derivative of $x\mapsto x^{-1/2}$ at $x=c^2$ is $-1/(2|c|^3)$, giving the stated limit.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=100), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.4. Computing the inverse of the derivative with zero left trace is posed as an exercise in Problem 2.20, printed p. 88. It supplies the first-order inverse used in the proof. The completed-square estimate, two-sided finite-radius bounds and second-order ray limit for the Volterra inverse are deductions here.
