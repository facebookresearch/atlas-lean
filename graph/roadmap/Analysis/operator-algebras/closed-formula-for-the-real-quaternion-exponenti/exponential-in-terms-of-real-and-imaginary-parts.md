# Exponential in terms of real and imaginary parts

Write a real quaternion as $q=a+v$, where $a$ is real and $v=bi+cj+dk$ is purely imaginary, with real coordinates $b,c,d$ in the standard quaternion units $i,j,k$. Let $r=‖v‖=\sqrt{b^2+c^2+d^2}$ be its Euclidean length. The quaternion exponential, defined by the power series $e^q=\sum_{n=0}^{\infty}q^n/n!$, has the closed form

$$e^a\left(\cos r+\frac{\sin r}{r}v\right).$$

The real numbers in this expression act by scalar multiplication or embed as real quaternions. Mathlib takes division by zero to be zero: when $r=0$, the imaginary term vanishes and the formula gives $e^a$.

Source: Mathlib, [`Quaternion.exp_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/QuaternionExponential.lean#L104 "Quaternion.exp_eq").
