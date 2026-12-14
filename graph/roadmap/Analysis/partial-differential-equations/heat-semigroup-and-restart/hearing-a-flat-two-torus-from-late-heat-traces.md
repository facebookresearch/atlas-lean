# Hearing a flat two-torus from late heat traces

Let $X=\mathbb R^2/\Gamma$ be an unknown Euclidean flat two-torus, where $\Gamma$ is a full-rank period lattice. The scalar measurement is the unnormalized heat trace $Z(t)=\operatorname{tr}(e^{t\Delta_X})$ at known positive times tending to infinity. The diffusivity is one, or is known and absorbed into $t$. No boundary, marked lattice basis, area measurement, or labels for the individual eigenfunctions are supplied. Full-spectrum rigidity of flat two-tori is classical. Here three successive decay rates of the measured trace determine $X$ up to isometry.

Write $r(F)=\lim_{t\to\infty}-t^{-1}\log F(t)$ along the given times and $\Theta_A(t)=\sum_{m\in\mathbb Z}e^{-t A m^2}$. In the following order compute

$$A=r(Z-1),\qquad B=r(Z-\Theta_A),\qquad C=r(Z-\Theta_A-2e^{-tB}).$$

The residuals are positive. The **angular-frequency lattice** dual to $\Gamma$ has a basis of Gram matrix

$$G=\begin{pmatrix}A & (A+B-C)/2\\ (A+B-C)/2 & B\end{pmatrix}.$$

Consequently a basis of $\Gamma$ has Gram matrix $(2\pi)^2G^{-1}$. The three rates need not be distinct. The second subtraction removes precisely *two copies* of $B$, not the whole eigenspace at $B$.

Equivalently, the Laplace eigenvalues with multiplicities through the **inclusive** cutoff $2B$ determine the torus. Here $B$ is the smallest squared frequency independent of a shortest dual vector. The universal factor $2$ cannot be decreased, even on tori where $A=B$. There is no fixed number of lowest eigenvalues, counted with multiplicity, that suffices without a restriction on the shape. The claims concern exact identification, not the numerical conditioning of subtracting heat traces.

## Depends on

- [Dual lattice](../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md): use the angular dual $\Lambda=\{v:v\cdot\gamma\in2\pi\mathbb Z\ \text{for all }\gamma\in\Gamma\}$. This is $2\pi$ times the integer-pairing dual lattice of the link. Orthogonal changes of coordinates preserve the flat metric, and integral changes of lattice basis do not change the quotient. In particular a Gram matrix specifies an isometry class, not a preferred orientation.

## Proof depends on

- [Fourier coefficients of a Fourier monomial on the 2-torus](../../harmonic-analysis/fourier-series/brezis-gallou-t-inequality-on-the-two-dimensiona/fourier-coefficients-and-the-lowest-shell-witnes/m-fourier-coeff-monomial.md): in period-basis coordinates the torus characters are the usual Fourier monomials on the unit two-torus. They form an orthonormal basis in normalized Haar measure by the ordinary Fourier series in two variables. In Euclidean coordinates a character is $x\mapsto e^{iv\cdot x}$ with $v\in\Lambda$, and differentiating twice gives the eigenvalue $|v|^2$ of $-\Delta_X$. The heat trace therefore counts vectors, not just distinct squared lengths:

$$Z(t)=\sum_{v\in\Lambda} e^{-t|v|^2}.$$

The sum converges for $t>0$, since in any fixed lattice basis $|v|^2$ bounds below a positive multiple of the sum of the squared integer coordinates. The trace does not depend on whether the Fourier basis uses normalized or unnormalized spatial measure. There is one constant mode. For any nonempty submultiset of these squared lengths with minimum $d$, multiplying its heat sum by $e^{td}$ gives a limit equal to the positive finite multiplicity of $d$, by dominated convergence using any fixed positive starting time. Its logarithmic decay rate is therefore $d$, even along arbitrarily sparse times tending to infinity.

Choose a shortest nonzero vector $u$ of $\Lambda$, so $|u|^2=A$. It is primitive: a proper integer multiple would have a shorter nonzero divisor. In a lattice basis its coordinates are relatively prime, hence Bézout's identity completes it to a basis $u,w$. Replace $w$ by $w-mu$ with the closest integer $m$ to $(u\cdot w)/A$, and change its sign if necessary to get a basis $u,v$ with $d=u\cdot v\in[0,A/2]$. Put $b_0=|v|^2$ and $h^2=b_0-d^2/A$, the squared perpendicular height. Since $v$ itself cannot be shorter than $u$, $b_0\ge A$ and $h^2\ge3A/4$. The squared length of $ju+kv$ is

$$ A(j+kd/A)^2+k^2h^2.$$

For $|k|\ge2$ this is at least $4h^2>A+b_0$: indeed $3h^2>A+d^2/A$ by the preceding bounds. For $|k|=1$, the shortest choices include $\pm v$ and have squared length $b_0$ by the reduction of $d$. Exactly the vectors with $k=0$ contribute $\Theta_A$. Thus the least remaining squared length is $B=b_0$. Upon deleting just $v,-v$, the least length squared among the other $|k|=1$ vectors is $A+B-2d$, achieved by $\pm(v-u)$: with $k=1$ we minimize over the nonzero integers $j$, and $-1$ is a closest such integer to $-d/A$. The $|k|\ge2$ bound excludes a smaller value. This proves the formula for $C$ and for the Gram matrix. The period basis dual to the columns of a basis matrix $M$ of $\Lambda$ has matrix $2\pi M^{-\mathsf T}$, giving the stated inverse Gram formula. When the shortest line is not unique this construction still returns the same numerical $A,B,C$, since the subtractions depend only on numbers with multiplicity, not on labels.
- [Heat evolution for a nonpositive self-adjoint operator](../weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/spectral-heat-evolution.md): the decay factors correspond to the semigroup with nonpositive generator $\Delta_X$. The same reconstruction can work directly from an increasing multiset of eigenvalues instead of from semigroup traces. Remove the zero mode, read $A$ as the least entry, then subtract exactly two copies at each nonzero $m^2 A$ for $m=1,2,\ldots$ within the supplied window. This leaves every coincident contribution of another line intact. The first residual value gives $B$ and removing precisely two copies there leaves the entry $C\le A+B\le2B$. For example $d=A/2$ gives $C=B$; the rectangular equal-length case has $A=B$ and $C=2B$. Thus a window including $2B$ always suffices. One may also read entries successively until the three minima are found, rather than knowing the cutoff in advance.

For sharpness fix any factor $s<2$. Take angular dual Gram matrices with both diagonal entries one, and off-diagonal entries respectively zero and a small positive $d<1/2$ with $2-2d>s$. Both have $A=B=1$: among vectors outside $\mathbb Zu$ the argument above gives the shortest $v$ and next squared length $2-2d$, and the only other vectors on the shortest line have squared length at least four. Thus below or at $sB$ the two spectra agree, even with all multiplicities. They are not isometric: their dual covolumes $1$ and $\sqrt{1-d^2}$ differ, so the tori have different areas. At $s$ below the first positive level the same pair also works. Finally for any prescribed number $N$ take rectangular angular duals generated by $(1,0)$ and $(0,M)$, with two distinct $M>N+1$. The first $N$ positive entries then come solely from the common shortest line with its two signs; the tori have different areas. This explains why a bound expressed in terms of the second independent frequency cannot be replaced by a universal fixed eigenvalue count.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=181), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.B, Definition 4.B.3 and (4.B.6)–(4.B.9), printed p. 171, for lattice Fourier expansions and the angular dual convention; §6.1.1, (6.1.5), printed p. 209, for the decay of a separated heat mode. Full-spectrum rigidity in dimension two is classical. The three large-time residuals, multiplicity bookkeeping, sharp finite cutoff and lack of a uniform eigenvalue count are proved here.
