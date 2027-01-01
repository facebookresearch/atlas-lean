# Unit translation of the trapezoidal contour error kernel

For every integer $n \ge 1$ and every real $y \ne 0$, the [trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md) takes the same value at $iy$ and at $1+iy$:

$$
S_n(1+iy) = S_n(iy).
$$

Both points have imaginary part $y \ne 0$, so both lie in the domain of $S_n$.

## Depends on

- [Trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md)

## Proof depends on

- [Periodicity of the complex cotangent](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/periodicity-of-the-complex-cotangent.md)
- [Zeros of the complex sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/zeros-of-the-complex-sine.md)
- [Exponential form of the trapezoidal contour error kernel](exponential-form-of-the-trapezoidal-contour-error-kernel.md), for the exponential argument below.

## Proof

In the [exponential form of the kernel](exponential-form-of-the-trapezoidal-contour-error-kernel.md), the sign of $y$ selects the same branch at $iy$ and $1+iy$. In the upper branch the exponential gains a factor $e^{-2\pi i n}$ under the shift by $1$; in the lower branch it gains a factor $e^{2\pi i n}$. Both factors are $1$ because $n$ is an integer.

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 4, immediately before (4.12), p. 5. <https://doi.org/10.1098/rspa.2013.0571>
- Javed and Trefethen, [manuscript version](https://ora.ox.ac.uk/objects/uuid:c3ba1276-d306-4497-beb5-b197132c71bb/files/mb1f9ca604ac6e898ca4226f43381f7d7): Section 4, (18), p. 6, and the sentence immediately before (25), p. 7.
