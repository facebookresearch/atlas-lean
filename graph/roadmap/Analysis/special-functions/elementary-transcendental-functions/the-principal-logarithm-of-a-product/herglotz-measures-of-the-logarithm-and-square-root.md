# Herglotz measures of the principal logarithm and square root

On $\Omega=\mathbb C\setminus(-\infty,0]$ take the principal branches. Write $K(t,z)=(t-z)^{-1}-t/(1+t^2)$ for the regularized Cauchy kernel. Then

$$
\operatorname{Log}z=\int_{-\infty}^0 K(t,z)\,dt,\qquad
\sqrt z=\frac1{\sqrt2}+\frac1\pi\int_{-\infty}^0 K(t,z)\sqrt{-t}\,dt.
$$

These are Herglotz representations with no linear drift. Their representing measures are supported on the nonpositive ray, with Lebesgue densities $1$ and $\sqrt{-t}/\pi$ on the negative axis, respectively; neither measure has an atom at zero. The integrals converge absolutely with the subtraction inside the kernel.

## Depends on

- [Principal logarithm](principal-logarithm.md): on the slit plane the argument lies strictly between $-\pi$ and $\pi$, giving $\operatorname{Log}i=i\pi/2$.
- [Principal value of a complex power](principal-value-of-a-complex-power.md): the square root is $\exp(\operatorname{Log}(z)/2)$, positive on the positive ray and with real part $1/\sqrt2$ at $i$.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): on a compact subset of $\Omega$, $K(t,z)=(1+tz)/((t-z)(1+t^2))$ and $\partial_z K=(t-z)^{-2}$ are both $O((1+t^2)^{-1})$ uniformly for $t\le0$. This bound is integrable against both displayed densities. Thus both right sides are holomorphic, with derivatives found under the integral sign.
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): at $x>0$ the derivative of the log integral is $\int_0^\infty (s+x)^{-2}\,ds=1/x$. The square-root integral without $1/\pi$ has derivative $\int_0^\infty \sqrt s/(s+x)^2\,ds$. Substitute $s=x\tan^2\theta$ to obtain $(2/\sqrt x)\int_0^{\pi/2}\sin^2\theta\,d\theta=\pi/(2\sqrt x)$. Hence each right side minus its proposed branch has zero derivative on the positive ray.
- [A holomorphic function not identically zero has finitely many zeros in a disc](../../../complex-analysis/cauchy-theory/finite-zeros-in-ball-of-not-identically.md): these differences are constant on the positive ray. After subtracting those constants the differences vanish on a disk about $1$ by the isolated-zero property. Overlapping disks with closures in the connected slit plane continue this zero identity to all of $\Omega$. Both constants are real, since all expressions are real at positive $x$. At $z=i$ the kernel is $i/(1+t^2)$, so the real parts of the right sides are $0$ and $1/\sqrt2$, agreeing with those of the branches and fixing the constants to zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=134), AMS Graduate Studies in Mathematics 157 (2014), §3.4, example after the proof of Theorem 3.20, printed p. 122; representation convention (3.94)–(3.97), p. 121, and principal branches, p. 120. The square-root density here corrects the missing factor $1/\pi$ in the displayed example, as verified by differentiation on the positive ray.
