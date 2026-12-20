# Closed formula for the real quaternion exponential

Write a real quaternion as $q=a+v$, with $a$ real and $v$ purely imaginary, and put $r=‖v‖$. Its exponential is

$$e^a\left(\cos r+\frac{\sin r}{r}v\right).$$

The real numbers in this expression act by scalar multiplication or embed as real quaternions. Mathlib takes division by zero to be zero: when $r=0$, the imaginary term vanishes and the formula gives $e^a$.

## Idea

For a purely imaginary quaternion of unit norm, the exponential lies in the real plane spanned by that quaternion and $1$. The cosine term is the real coordinate and the sine term is the other coordinate.

## Statements

- [Exponential in terms of real and imaginary parts](exponential-in-terms-of-real-and-imaginary-parts.md) (`Quaternion.exp_eq`)
