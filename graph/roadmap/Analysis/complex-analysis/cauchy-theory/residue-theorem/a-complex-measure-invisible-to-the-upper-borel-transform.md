# A nonzero complex measure with zero upper-half-plane Borel transform

Give the real line the complex Borel measure $d\mu(t)=(t-i)^{-2}\,dt$ and set $B_\mu(z)=\int_{\mathbb R}(t-z)^{-1}\,d\mu(t)$ for $z\notin\mathbb R$. Then $\mu$ has finite total variation, and

$$B_\mu(z)=\begin{cases}0,&\operatorname{Im} z>0,\\[2pt]-2\pi i/(z-i)^2,&\operatorname{Im} z<0.\end{cases}$$

Here the same measure is used in both half-planes.

## Depends on

- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md): the density has absolute value $(1+t^2)^{-1}$, integrable on the line (bounded on $[-1,1]$ and at most $t^{-2}$ outside). The reciprocal kernel has absolute value at most $1/|\operatorname{Im}z|$, so the transform integral is absolutely convergent.

## Proof depends on

- [Residue theorem for a simple closed curve](two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): fix $z$ off the line and set $h_z(w)=1/((w-i)^2(w-z))$. Integrate along the diameter from $-R$ to $R$ and close by the lower semicircle, taking $R>2(1+|z|)$. This contour is clockwise, so reversing the positively oriented formula gives $-2\pi i$ times the sum of the enclosed residues. The fixed pole at $i$ stays outside even when $z=i$. For $\operatorname{Im}z>0$ there are no interior poles. For $\operatorname{Im}z<0$ the sole interior pole is $z$, simple with coefficient $(z-i)^{-2}$: subtracting $(z-i)^{-2}/(w-z)$ leaves a function analytic at $z$.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): on the semicircle both $|w-i|$ and $|w-z|$ exceed $R/2$, so $|h_z(w)|\le8/R^3$. A constant-speed parametrization on $[0,1]$ has speed $\pi R$; the arc integral is at most $8\pi/R^2$ in modulus. It tends to zero, leaving the stated real-line transform. Its lower-half-plane value is nonzero, which also proves $\mu\ne0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=140), AMS Graduate Studies in Mathematics 157 (2014), §3.4, Problem 3.30, printed p. 128. Computing the Borel transform of this particular complex density is posed as an exercise in Problem 3.30; the preceding Problem 3.29 specifies the transform on both half-planes. The contour evaluation and the consequence about upper-half-plane data are supplied here.
