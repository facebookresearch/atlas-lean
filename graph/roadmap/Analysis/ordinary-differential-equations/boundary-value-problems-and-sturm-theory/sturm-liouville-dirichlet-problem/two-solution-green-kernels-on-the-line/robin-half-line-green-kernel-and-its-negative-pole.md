# The free half-line Robin resolvent and its negative eigenvalue

On complex $L^2(0,\infty)$ let $H_hu=-u''$ on the $H^2$ domain with $u'(0)=h u(0)$, for real $h$. Also allow $h=\infty$ to denote the Dirichlet condition $u(0)=0$. For $z\notin[0,\infty)$ put $\kappa=\sqrt{-z}$ with $\Re\kappa>0$. Except at $z=-h^2$ when $h<0$, the integral kernel of $(H_h-zI)^{-1}$ is

$$
 G_h(z;x,y)=\frac{1}{2\kappa}\left[e^{-\kappa|x-y|}+\frac{\kappa-h}{\kappa+h}e^{-\kappa(x+y)}\right],\qquad x,y>0,
$$

with reflection factor $-1$ in the Dirichlet case. The spectrum on $[0,\infty)$ is purely absolutely continuous, and zero is not an eigenvalue. There is no other spectrum unless $h<0$, in which case $E=-h^2$ is a simple eigenvalue. The coefficient of $(E-z)^{-1}$ in the Green kernel is then $2|h|e^{h(x+y)}$: it is the kernel of the orthogonal projection onto the bound state, not its negative.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): take the self-adjoint half-line realization with the stated real boundary relation. The resolvent convention is $H_h-zI$, not $zI-H_h$.
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): here $H^2$ means square integrability of the function and its first two weak derivatives. Its value and increasing-coordinate first derivative at the finite end are their one-sided traces.
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): absolute continuity on the half-line means that every spectral projection of a Lebesgue-null subset there is zero. The projection of a singleton is the projection onto its eigenspace.

## Proof depends on

- [Derivative jump of the Green kernel at the diagonal](deriv-within-kernel-jump.md): away from $x=y$ each branch solves $u^{\prime\prime}=\kappa^2u$. The right branch decays at infinity. At zero the two exponentials have coefficients $1$ and $c$ and satisfying the Robin relation requires $\kappa(1-c)=h(1+c)$; Dirichlet requires $1+c=0$. The branches are continuous at $x=y$ and their derivative there jumps by $-1$, as required for the negative second derivative. The translation kernel is bounded on $L^2$ by its integrable absolute majorant (extend the input by zero and integrate translates); the image term is rank one since $e^{-\kappa x}\in L^2$. The first derivative has the same bounds and the second follows from the equation. Thus integration gives a solution in the domain. An $L^2$ homogeneous solution at infinity is proportional to $e^{-\kappa x}$, so the boundary condition gives uniqueness unless $\kappa=-h$. This proves there are no other spectral points off the positive ray.
- [Orthogonal projection onto the line of a unit vector](../../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): for $h<0$ the normalized eigenfunction is $\sqrt{2|h|}\,e^{hx}$. Multiplying $G_h$ by $E-z=\kappa^2-h^2$ and passing to $\kappa=-h$ gives its projection kernel. At positive energy the solutions are sinusoids, and at zero they are affine: none but zero belongs to $L^2$ on the half-line.
- [Stieltjes inversion formula](../../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md): test the resolvent on a compactly supported smooth input $f$. Its diagonal coefficient is the Stieltjes transform of the finite spectral measure of $f$. On compact positive energy intervals the displayed kernel has continuous upper boundary values, uniformly bounded for $x,y$ in the support of $f$; indeed $\kappa$ approaches $-i\sqrt\lambda$ and no denominator vanishes. Inversion gives an absolutely continuous spectral measure on each such interval. Density of these tests and boundedness of spectral projections exclude any singular part there; there is no atom at zero. Finally, every $k^2\ge0$ belongs to the spectrum: choose smooth unit $L^2$ bump $\chi$ supported in $(1,2)$ and domain vectors $N^{-1/2}\chi(x/N)e^{ikx}$. Their defects under $H_h-k^2I$ tend to zero by differentiation, precluding a bounded inverse.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=256), AMS Graduate Studies in Mathematics 157 (2014), §9.5, Problem 9.13, printed p. 244: determining the spectrum at a general boundary angle is posed as an exercise in Problem 9.13. The product Green kernel is Lemma 9.7, (9.27)–(9.28), pp. 224–225; the boundary angle and free decaying solution are (9.44)–(9.45), p. 234, and (9.66)–(9.70), p. 237. Here the kernel is evaluated with $h=\cot\alpha$ for $0<\alpha<\pi$ and the separate Dirichlet case. Stieltjes inversion is Theorem 3.23, (3.104), pp. 123–124.
