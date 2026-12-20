# Mean energy from one complex return amplitude

At a known time $t>0$, measure the **complex** number $c=\langle v,e^{-itA}v\rangle$ for a unit vector $v$ and a self-adjoint generator $A$. Inner products are linear in the second variable. Suppose the spectral law in this state is supported in a known band $[a,b]$, $a<b$; the endpoints need not themselves be observed energies. What are the possible values of $\langle v,Av\rangle$? No dimension or level multiplicities are prescribed. In particular this is not a measurement of $|c|^2$ or of the full operator $e^{-itA}$.

Use the phase coordinate $X=t(\lambda-a)\in[0,T]$, $T=t(b-a)$, and rotate and conjugate the record to $z=e^{-ita}\overline c$. A compatible law has $\mathbb E e^{iX}=z$; its mean energy is $a+\mathbb E X/t$. First require $|z|\le1$. If $T<2\pi$, require also $\operatorname{Re}(e^{-iT/2}z)\ge\cos(T/2)$. These are the entire feasibility conditions.

**Strictly inside the unit circle.** For $|z|<1$, draw the ray from $1$ through $z$ to its second intersection $e^{i\beta}$ with the unit circle. Define

$$w(z)=\frac{|1-z|^2}{2(1-\operatorname{Re}z)},\qquad e^{i\beta}=1+(z-1)/w(z),\quad 0<\beta<2\pi,\qquad L(z)=w(z)\beta.$$

Thus $z=(1-w)+we^{i\beta}$ with $0<w<1$. Put $z'=e^{iT}\bar z$. The exact interval of phase means is

$$L(z)\ \le\ \mathbb E X\ \le\ T-L(z').$$

The unique minimizing law has weights $1-w(z),w(z)$ at $0,\beta$. The unique maximizing law is obtained by applying $y\mapsto T-y$ to the minimizing law for $z'$. Every intervening mean occurs. This construction works even when the band spans many full turns. For fixed feasible $T,z$ with $|z|<1$, the quadratic Wasserstein distance between the law of $X$ and the minimizing law is at most a finite constant depending only on $T,z$ times $\sqrt{\mathbb E X-L(z)}$; the reflected bound holds at the upper endpoint. The exponent cannot be improved in general, even with the band and complex record fixed.

**On the unit circle.** If $|z|=1$, take precisely the lifts $x\in[0,T]$ with $e^{ix}=z$. All compatible laws are the probabilities supported on these points; all means between the first and last lift occur, with point masses as the unique endpoint laws. In particular $z=1$ does not by itself force zero mean if $T\ge2\pi$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the state law $\mu(J)=\|P_A(J)v\|^2$ and $\langle v,Av\rangle=\int\lambda\,d\mu(\lambda)$.
- [Characteristic function of a measure](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md): the record in the phase coordinate is one value of a characteristic function.
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the distance in the stability clause, with $p=2$.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the scalar spectral integral for $c$, and multiplication operators realizing every law on the band.

## Expansion

A good expansion links:

- a page stating that the mean of a probability measure supported on a compact subset of $\mathbb R^2$ lies in the convex hull of that set;
- a page describing the convex hull of a closed arc of the unit circle (the disc cut by the arc's chord, or the whole disc for the full circle);
- a page stating that the spectral law of the constant function $1$ under multiplication by the coordinate on $L^2(\mu)$ is $\mu$;
- a page stating the triangle inequality for the quadratic Wasserstein distance.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5), printed p. 64, for state expectation; §3.1, (3.17)–(3.18), printed p. 102, for scalar spectral integrals and their norms; §5.1, Theorem 5.1(i), printed p. 145, for the unitary evolution convention. The main result is derived here.
