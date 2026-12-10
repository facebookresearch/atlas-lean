# Moment closure for polynomial-preserving generators

Let $E\subseteq\mathbb R^d$ be compact, let $n\ge 0$ be an integer, and let $\mathcal P_n$ be the real polynomials of total degree at most $n$, regarded as functions on $E$. Choose a basis $p_1,\ldots,p_r$ **after restriction**: two polynomials that agree on $E$ are the same element of $\mathcal P_n$. Suppose that the linear operator $A$ has $\mathcal P_n\subseteq\mathcal D(A)$ and $A\mathcal P_n\subseteq\mathcal P_n$. Define the matrix $C$ by its **rows**:

$$Ap_i=\sum_{j=1}^r c_{ij}p_j\quad\text{on }E.$$

Let $X$ be a càdlàg solution of the [martingale problem](martingale-problems-generic-definition.md) for $A$ with initial law $\mu$. Write $m(t)$ for the column with entries $m_i(t)=\mathbb E[p_i(X_t)]$, so that $m_i(0)=\int_E p_i\,d\mu$. Then for every $t\ge 0$,

$$m(t)=m(0)+\int_0^t C m(s)\,ds,\qquad m(t)=e^{tC}m(0).$$

**Proof.** Fix $T>0$. Both $p_i$ and $Ap_i$ are continuous on $E$: for $Ap_i$ this follows from its expansion in the basis. Compactness makes both bounded. The map $(s,\omega)\mapsto X_s(\omega)$ on $[0,T]\times\Omega$ is jointly measurable: sample $X$ at the right endpoint of each interval of a dyadic subdivision of $[0,T]$ (use $X_0$ at zero). Each such step process is jointly measurable since each sampled random variable is measurable; right continuity gives the pointwise limit. In particular $m_i$ is bounded and measurable, and

$$\int_0^T \mathbb E\bigl[|Ap_i(X_s)|\bigr]\,ds\le T\sup_E |Ap_i|<\infty.$$

The compensated increment $p_i(X_t)-p_i(X_0)-\int_0^t Ap_i(X_s)\,ds$ is a true martingale starting at zero, so its expectation is zero. By Fubini, for $0\le t\le T$,

$$m_i(t)-m_i(0)=\int_0^t\mathbb E[Ap_i(X_s)]\,ds=\int_0^t\sum_{j=1}^r c_{ij}m_j(s)\,ds.$$

The sum is row $i$ of $C$ applied to the moment column; this gives the asserted integral equation. Its right-hand side is an indefinite integral of a bounded measurable vector plus a constant. Thus $m$ is absolutely continuous and $m'=Cm$ almost everywhere. Now $Cm$ is continuous, so the integral equation gives the derivative everywhere in the interior (the right derivative at zero).

For any absolutely continuous solution of that equation, the product $e^{-tC}m(t)$ is absolutely continuous. The matrix exponential satisfies $(e^{-tC})'=-e^{-tC}C$, so the product has derivative $-e^{-tC}Cm(t)+e^{-tC}Cm(t)=0$ almost everywhere. It is therefore constant, equal to $m(0)$. Multiplying by $e^{tC}$ gives the claimed solution: the two exponentials are inverses, as is also seen by differentiating their product, using that both commute with $C$ by their power series. Conversely $e^{tC}m(0)$ has derivative $Ce^{tC}m(0)$ and the given initial value. This proves uniqueness on $[0,T]$, and $T$ was arbitrary.

**First moments.** Since an initial probability law on $E$ is given, $E$ is nonempty; for $n=0$ one may take the sole basis function to be $1$, whose moment stays $1$. For $n=1$ the constant function is still included. Write $x_k$ for the $k$th coordinate restricted to $E$. Invariance gives $Ax_k=b_k+\sum_j B_{kj}x_j$ on $E$. Applying the same expectation identity to $x_k$ and using $\mathbb E[1]=1$, the coordinate mean $u(t)=\mathbb E[X_t]$ satisfies

$$u(t)=u(0)+\int_0^t\bigl(b+Bu(s)\bigr)\,ds.$$

The augmented column $\binom{1}{u(t)}$ thus satisfies a homogeneous linear system with matrix $\left(\begin{smallmatrix}0&0\\ b&B\end{smallmatrix}\right)$, whereas $u'=b+Bu$ for the coordinates alone is affine. No independence of $1,x_1,\ldots,x_d$ on $E$ is needed: different affine representations of $Ax_k$ agree at $X_s$ and hence give the same expected drift.

For example, take the two states $(0,1)$ and $(1,0)$, with jump rate $2$ from the first to the second and $1$ in reverse. Writing $x$ for the first coordinate, the second is $1-x$, so $(1,x)$ is a basis. The generator acts by rate times the change across the jump: $A1=0$, and $Ax$ takes the values $2,-1$, respectively. Thus $Ax=2-3x$ and the matrix on the moment column is $C=\left(\begin{smallmatrix}0&0\\2&-3\end{smallmatrix}\right)$. If $\mathbb E X_0^{(1)}=1/4$, it gives initial derivative $(0,5/4)^{\top}$; its transpose would give $(1/2,-3/4)^{\top}$, even changing the constant moment.

**A quadratic test function.** For the neutral Wright–Fisher generator $Af=\tfrac12 x(1-x)f''$ on $[0,1]$, let $h(x)=2x(1-x)$. Then $h'(x)=2-4x$, $h''(x)=-4$, and $Ah(x)=-2x(1-x)=-h(x)$, including at both endpoints. The coordinate test $f(x)=x$ has $Af=0$, so $\mathbb E X_t=\int_{[0,1]}x\,\mu(dx)$. For $v(t)=\mathbb E[h(X_t)]$ the same identity gives $v(t)=v(0)-\int_0^t v(s)\,ds$. Hence $(e^t v(t))'=0$ and

$$\mathbb E[h(X_t)]=e^{-t}\int_{[0,1]}2x(1-x)\,\mu(dx).$$

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Derivative of the matrix exponential](../finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-forward.md) (the formula for any finite real square matrix; $C$ need not be a rate matrix)

## Expansion

Identify a published passage for moment closure on a finite-dimensional invariant space of restricted polynomials under the martingale-problem hypotheses above. Distinguish the degree-one specialization with constants from a homogeneous coordinate equation, and identify the scalar generator normalization used for the quadratic example.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658> (background on moment duality).
