# Exponential in terms of real and imaginary parts

Write a real quaternion as $q=a+v$, with $a$ real and $v$ purely imaginary, and put $r=‖v‖$. Its exponential is

$$e^a\left(\cos r+\frac{\sin r}{r}v\right).$$

The real numbers in this expression act by scalar multiplication or embed as real quaternions. Mathlib takes division by zero to be zero: when $r=0$, the imaginary term vanishes and the formula gives $e^a$.

Source: Mathlib, [`Quaternion.exp_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/QuaternionExponential.lean#L104 "Quaternion.exp_eq").
