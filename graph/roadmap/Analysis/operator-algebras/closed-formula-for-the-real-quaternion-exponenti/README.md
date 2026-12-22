# Closed formula for the real quaternion exponential

Write a real quaternion as $q=a+v$, where $a$ is real and $v=bi+cj+dk$ is purely imaginary, with real coordinates $b,c,d$ in the standard quaternion units $i,j,k$. Let $r=‖v‖=\sqrt{b^2+c^2+d^2}$ be its Euclidean length. The quaternion exponential, defined by the power series $e^q=\sum_{n=0}^{\infty}q^n/n!$, has the closed form

$$e^a\left(\cos r+\frac{\sin r}{r}v\right).$$

The real numbers in this expression act by scalar multiplication or embed as real quaternions. Mathlib takes division by zero to be zero: when $r=0$, the imaginary term vanishes and the formula gives $e^a$.

## Idea

The identity $v^2=-r^2$ separates the exponential series into two familiar series. The even powers of $v$ are the real scalars $(-1)^m r^{2m}$, so their terms sum to $\cos r$. Each odd power is the preceding even power times $v$; for $r>0$ their terms sum to $(\sin r/r)v$. Since the real part $a$ commutes with $v$, its only effect is the factor $e^a$. In particular, along any unit imaginary direction $u$, this gives Euler’s formula $e^{tu}=\cos t+(\sin t)u$ for every real $t$, with $u$ playing the role of the complex unit.

## Statements

- [Exponential in terms of real and imaginary parts](exponential-in-terms-of-real-and-imaginary-parts.md) (`Quaternion.exp_eq`)
