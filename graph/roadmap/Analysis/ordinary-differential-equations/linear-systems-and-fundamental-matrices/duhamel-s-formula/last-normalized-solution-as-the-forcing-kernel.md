# The two-time forcing kernel of a variable-coefficient scalar linear equation

Let $n\ge1$ be an integer, let $I\subseteq\mathbb R$ be an interval with nonempty interior, and let $q_0,\ldots,q_{n-1},g:I\to\mathbb R$ be continuous. At an endpoint belonging to $I$, take time derivatives from within $I$. Consider the monic equation

$$x^{(n)}(t)+\sum_{k=0}^{n-1}q_k(t)x^{(k)}(t)=g(t),\qquad x^{(0)}=x.$$

For $s\in I$ and $1\le j\le n$, let $\phi_j(t,s)$ solve the homogeneous equation in the first variable with $\partial_t^k\phi_j(s,s)=1$ if $k=j-1$ and $0$ otherwise, for $0\le k<n$. At an initial time $t_0\in I$ prescribe $x^{(k)}(t_0)=a_k$ for $0\le k<n$. The unique solution is

$$x(t)=\sum_{k=0}^{n-1}a_k\phi_{k+1}(t,t_0)+\int_{t_0}^{t}\phi_n(t,s)g(s)\,ds,\qquad t\in I.$$

In the integral the homogeneous solution is normalized at the integration time $s$, not at $t_0$. Its derivative of order $n-1$ at $s$ is one, with all lower initial values zero.

## Depends on

- [Fundamental matrix of a linear system](../fundamental-matrix-linear-system.md): the principal matrix is the homogeneous evolution with identity initial matrix; its columns correspond to the coordinate initial data.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the scalar equation uses ordinary time derivatives through order $n$.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): continuity of the coefficient and forcing functions is in the time variable.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integration from $t_0$ to $t$ uses the indicated orientation.

## Proof depends on

- [Variation of constants for time-varying linear systems](../variation-of-parameters-time-varying.md): form the first-order system on $(x,x',\ldots,x^{(n-1)})$. Its coefficient matrix has ones on the superdiagonal and last row $(-q_0,\ldots,-q_{n-1})$, and the forcing vector is $(0,\ldots,0,g)$. Its principal matrix has $(k+1,j)$ entry $\partial_t^k\phi_j(t,s)$. Thus the first component of the homogeneous term uses all $n$ columns and the first component of the forcing term uses only the last column. The matrix formula applies on the compact segment joining the two times.

## Related topics

- [Forward uniqueness of the Duhamel solution](forward-duhamel-eq-on.md): that forward formula uses a constant generator; here the last row of the companion system can vary with time.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=98), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §3.5, Theorem 3.13, (3.102)–(3.108), p. 87. The proof invokes the first-order variation-of-constants formula, [§3.4, Theorem 3.12, (3.97), p. 84](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=95).
- Pinned Mathlib: [iterated one-variable derivatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/IteratedDeriv/Defs.lean#L55-L61), and [continuous linear maps commute with the oriented integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L875-L877), applied here to the first-coordinate projection.
