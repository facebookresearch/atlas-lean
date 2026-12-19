# Unit shift of the trapezoidal contour kernel

**Lemma (Javed–Trefethen, manuscript, Section 4, immediately before (25), p. 7).** Let $a>0$, let $n\ge 1$ be an integer, and let $S_n$ be the [trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md). For every real $y$ with $0<|y|<a$,

$$
S_n(1+iy)=S_n(iy).
$$

**Proof.** In the [exponential form of the kernel](exponential-form-of-the-trapezoidal-contour-error-kernel.md), the sign of $y$ selects the same branch at $iy$ and $1+iy$. In the upper branch the exponential gains a factor $e^{-2\pi i n}$ under the shift by $1$; in the lower branch it gains a factor $e^{2\pi i n}$. Both factors are $1$ because $n$ is an integer.

## Depends on

- [Trapezoidal contour error kernel](trapezoidal-contour-error-kernel.md)

## Proof depends on

- [Exponential form of the trapezoidal contour error kernel](exponential-form-of-the-trapezoidal-contour-error-kernel.md)

## Sources

- M. Javed and L. N. Trefethen, A trapezoidal rule error bound unifying the Euler–Maclaurin formula and geometric convergence for periodic functions, *Proc. R. Soc. A* 470 (2014), 20130571, Section 4, immediately before (4.12), p. 5. <https://doi.org/10.1098/rspa.2013.0571> [Manuscript version](https://ora.ox.ac.uk/objects/uuid:c3ba1276-d306-4497-beb5-b197132c71bb/files/mb1f9ca604ac6e898ca4226f43381f7d7): Section 4, (18), p. 6, and the sentence immediately before (25), p. 7.
