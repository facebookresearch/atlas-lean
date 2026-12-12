# Sharp growth of the abstract wave group in the graph norm

Let $H$ be a nonnegative self-adjoint operator on a nonzero separable complex Hilbert space $X$. For $u^{\prime\prime}+Hu=0$, let $V(t)$ take initial displacement and velocity to displacement and velocity at time $t$, extended from classical data to $E=D(\sqrt H)\oplus X$. Give $E$ the inhomogeneous graph norm

$$
\|(f,v)\|_E^2=\|f\|^2+\|\sqrt H f\|^2+\|v\|^2.
$$

For every real $t$ the operator norm satisfies

$$
\|V(t)\|_{E\to E}\le \frac{\sqrt{4+t^2}+|t|}{2}.
$$

If $0\in\sigma(H)$, equality holds at every $t$, whether or not $H$ has a zero eigenvector. If instead $\delta=\inf\sigma(H)>0$, put $d=1/\sqrt{\delta(1+\delta)}$. Then $\|V(t)\|_{E\to E}\le(\sqrt{4+d^2}+d)/2$ for all $t$. Thus this group is uniformly bounded in the graph norm exactly when the spectrum is separated from zero.

## Depends on

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../../symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): the displacement uses the graph norm of $\sqrt H$, including $\|f\|^2$; the homogeneous energy alone does not include this term.
- [Spectral integration against a projection-valued measure](../../spectral-integration-against-a-pvm.md): the scalar functions of $H$ below are defined by spectral integration. The quotient $\sin(t\sqrt\lambda)/\sqrt\lambda$ is assigned its continuous value $t$ at $\lambda=0$.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../separable-unbounded-spectral-multiplication.md): represent $H$ by multiplication by $\lambda\ge0$ on a finite measure space. At frequency $w=\sqrt\lambda$, the scalar wave equation sends $(f,v)$ to $(Cf+Sv/w,-wSf+Cv)$, where $C=\cos(tw)$ and $S=\sin(tw)$. This follows by differentiating twice and checking the two initial values; at $w=0$ the solution is $f+tv$. Multiplying the first coordinate by $a=\sqrt{1+w^2}$ is an isometry from $E$ onto the ordinary two-component $L^2$ space, with inverse division by $a$. In these coordinates the matrix is $B_t(w)=\left(\begin{smallmatrix}C&aS/w\\-wS/a&C\end{smallmatrix}\right)$, and $B_t(0)=\left(\begin{smallmatrix}1&t\\0&1\end{smallmatrix}\right)$. Bounded-frequency data are dense by spectral truncation. The matrix bound below therefore gives the bounded extension to all graph-norm data.
- [The spectral norm is the largest singular value](../../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md): the determinant of $B_t(w)$ is one. For $w>0$ set $k=|S|/(wa)$; at zero set $k=|t|$. Since $a/w-w/a=1/(wa)$, the trace of $B_t(w)^*B_t(w)$ is $2+k^2$, also at zero. The singular values of $B_t(w)$ have product one, so they are $s$ and $1/s$ with $s\ge1$. Their squared sum is the trace just computed; hence $(s-1/s)^2=k^2$ and $\|B_t(w)\|=s=(\sqrt{4+k^2}+k)/2$. Now $|\sin(tw)|\le |tw|$ gives $k\le |t|$. In the gap case $w^2\ge\delta$ almost everywhere, so $|\sin(tw)|\le1$ gives $k\le d$. Integrating the squared pointwise norm bound proves both upper estimates. To prove sharpness at zero, for every $\epsilon>0$ the spectral subspace for $[0,\epsilon]$ is nonzero: otherwise multiplication by $1/\lambda$ off that interval would give a bounded inverse for $H$ (its image is in $D(H)$). Pick a unit vector $h_\epsilon$ there. Then $\|Hh_\epsilon\|\le\epsilon$. Fix $t$ and take a unit right singular vector $(\alpha,\beta)$ maximizing the norm of $B_t(0)$. In graph-normalized coordinates use the unit data $(\alpha h_\epsilon,\beta h_\epsilon)$. The error in replacing $B_t(\sqrt\lambda)$ by $B_t(0)$ on these data is at most $\sup_{0\le w\le\sqrt\epsilon}\|B_t(w)-B_t(0)\|$, which tends to zero by entrywise continuity. The resulting lower bound is $\|B_t(0)\|$, with no eigenvector assumption. It grows without bound as $|t|\to\infty$; since the spectrum is closed and nonnegative, the two cases exhaust the possibilities.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1, (5.8) and (5.10). Verifying the displayed propagator for the abstract wave equation is posed as an exercise in Problem 5.3, printed pp. 148–149. The sharp graph-norm estimate and the spectral-gap dichotomy are deductions here from that propagator, not assertions of the exercise.
