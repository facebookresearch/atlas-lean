# Fuller's writhe-difference formula for closed ribbons

Fuller's formula expresses the change in writhe between two closed curves as a single integral of their tangent fields, a local formula that makes writhe of supercoiled DNA computable without the Gauss double integral.

Let $C_0,C_1$ be smooth simple closed curves in $\mathbb{R}^3$ parametrized over a common interval by $s$ proportional to arclength, with unit tangents $\mathbf{T}_0(s),\mathbf{T}_1(s)$, and let $\mathrm{Wr}$ denote writhe, the Gauss double integral divided by $4\pi$. Assume $C_0$ can be deformed into $C_1$ through smooth simple closed curves $C_\lambda$ whose tangents satisfy $\mathbf{T}_\lambda(s)\ne-\mathbf{T}_0(s)$ for all $\lambda,s$.

**Theorem (Fuller, 1978).** Under the hypotheses above $\mathbf{T}_0\cdot\mathbf{T}_1>-1$ everywhere and

$$
\mathrm{Wr}(C_1)-\mathrm{Wr}(C_0)=\frac{1}{2\pi}\oint\frac{(\mathbf{T}_0\times\mathbf{T}_1)\cdot\bigl(\mathbf{T}_0'+\mathbf{T}_1'\bigr)}{1+\mathbf{T}_0\cdot\mathbf{T}_1}\,ds .
$$

Without the homotopy hypothesis, whenever $\mathbf{T}_0\cdot\mathbf{T}_1>-1$ everywhere the same identity holds modulo $2$.

## Depends on

None.

## Proof depends on

- [Curve Integral circle Path](../../../Analysis/complex-analysis/cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Writhe as the Gauss double integral and the Calugareanu-White decomposition of linking number
2. Variation of writhe under a homotopy of closed curves avoiding antipodal tangents
3. Integration of the variation to the single-integral formula and its reduction modulo two in general

## Sources

- [F. B. Fuller, *Decomposition of the linking number of a closed ribbon: a problem from molecular biology*, Proc. Natl. Acad. Sci. USA 75 (1978), 3557-3561](https://doi.org/10.1073/pnas.75.8.3557)
