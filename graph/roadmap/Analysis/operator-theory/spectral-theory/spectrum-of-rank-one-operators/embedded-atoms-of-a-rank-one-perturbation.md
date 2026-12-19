# An inverse-moment test for atoms created by a rank-one perturbation

Let $\mu$ be a probability measure on $\mathbb R$, $H=L^2(\mu;\mathbb C)$, and $\alpha\in\mathbb R\setminus\{0\}$. On the maximal domain of multiplication by $t$ set

$$
(A_\alpha f)(t)=t f(t)+\alpha\int f\,d\mu.
$$

For $E\in\mathbb R$ put $J_E=\int |t-E|^{-2}\,d\mu(t)$, assigning infinity at $t=E$. Then $E$ is an eigenvalue of $A_\alpha$ if and only if

$$
J_E<\infty\qquad\text{and}\qquad 1+\alpha\int (t-E)^{-1}\,d\mu(t)=0.
$$

The second integral is ordinary and absolutely convergent under the first condition; a principal value alone does not suffice. When both conditions hold the eigenspace is one-dimensional and the spectral measure of the constant vector $1$ for $A_\alpha$ has mass $1/(\alpha^2J_E)$ at $E$. No gap around $E$ in the support of $\mu$ is needed.

For example, take $d\mu(t)=\tfrac32t^2(1+t/2)\,dt$ on $[-1,1]$, zero elsewhere, and $\alpha=-2$. The perturbed spectral measure has mass $1/12$ at zero even though the unperturbed one is absolutely continuous. Zero lies in the interior of the perturbed spectrum.

## Depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../separable-unbounded-spectral-multiplication.md): the coordinate operator has domain $\{f:tf\in L^2(\mu)\}$ and is self-adjoint. The update is bounded self-adjoint since it is a real multiple of the orthogonal projection onto constants, so the sum on that domain is self-adjoint: in the adjoint identity one may move the bounded summand to the other side without changing the adjoint domain.
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md): the spectral mass at $E$ for $1$ is the squared norm of its projection onto the $E$-eigenspace, since the singleton spectral projector acts there as the identity and annihilates its orthogonal complement.

## Proof depends on

- [Square of the operator $x \mapsto f(x)\,y$](smul-right-mul-self.md): the rank-one term depends only on the scalar $c=\int f\,d\mu$. The eigenvalue equation becomes $(t-E)f=-\alpha c$. If $c=0$ then $f$ is supported at $E$; it vanishes even when $E$ is an atom, since a function on that single atom with zero integral is zero. A nonzero eigenvector thus has $c\ne0$. There can be no original atom at $E$, by evaluating the equation on it. Off $E$ every such vector is a multiple of $v(t)=(t-E)^{-1}$. This gives $J_E<\infty$ and integration forces the scalar condition. Conversely if both conditions hold, $v\in L^2$, $tv=1+Ev\in L^2$, and substitution makes $v$ an eigenvector.
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): project $1$ onto the unit vector $v/\sqrt{J_E}$. The squared norm is $|\int v\,d\mu|^2/J_E=1/(\alpha^2 J_E)$. In the example the density integrates to one, and cancellation of the powers of $t$ gives $\int t^{-1}\,d\mu=1/2$ and $J_0=3$, hence the stated mass.
- [Approximate eigenvalues lie in the spectrum](../approximate-point-spectrum/mem-spectrum-of-is-approximate-eigenvalu.md): in the example $A_\alpha$ is bounded. For any $s\in(-1,1)$ and small $\varepsilon>0$, choose a unit vector supported in $(s-\varepsilon,s+\varepsilon)$ with zero mean: take a normalized linear combination of indicators of two disjoint subintervals of positive mass, balancing their integrals. The rank-one term vanishes, so $\|(A_\alpha-s)f\|\le\varepsilon$. Hence the whole open interval belongs to the spectrum, and zero is not isolated.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Problem 6.4, printed p. 160, for the self-adjoint rank-one update; §4.1, (4.3)–(4.5), p. 132, for singleton spectral projections. The resolvent calculation is posed as an exercise in Problem 6.4. The real-energy inverse-moment criterion, spectral mass and embedded example here are deductions in the multiplication model, not the stated exercise.
