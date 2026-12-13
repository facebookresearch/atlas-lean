# The Dirichlet heat semigroup on an ordered interval chamber has a strictly positive determinant kernel

Fix $L,\kappa>0$, an integer $m\ge1$, and the chamber $C=\{0<x_1<\cdots<x_m<L\}$. Let $e_j(x)=\sqrt{2/L}\sin(j\pi x/L)$ and

$$
 K_t(x,y)=\sum_{j\ge1}e^{-\kappa t(j\pi/L)^2}e_j(x)e_j(y),\qquad D_t(x,y)=\det[K_t(x_i,y_j)]_{i,j=1}^m.
$$

For $t>0$, $D_t$ is the Dirichlet heat kernel on $C$ for the equation $u_t=\kappa\Delta u$, with ordinary $m$-dimensional Lebesgue measure. It vanishes when either argument reaches the chamber boundary. For all interior $x,y$ and $t,s>0$,

$$
 D_{t+s}(x,y)=\int_C D_t(x,z)D_s(z,y)\,dz,\qquad D_t(x,y)>0.
$$

Thus every ordered minor of the one-dimensional interval kernel is strictly positive, with no requirement that its two ordered lists of points coincide.

## Depends on

- [Heat Solution semigroup of exp growth](heat-solution-semigroup-of-exp-growth.md): the restart law means that applying heat evolution for $s$ and then $t$ gives evolution for $s+t$. Here the domain is an ordered chamber with absorbing walls, not the whole space; neither a factorial nor a normalized chamber measure enters the displayed integral.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale the sine basis from $[0,1]$ and take products on the cube $(0,L)^m$. They are orthonormal and complete: expand one coordinate at a time using Fubini, or approximate indicators of rectangles by products of finite sine sums and use their dense span. The cube heat evolution multiplies each product coefficient by $\exp[-\kappa t\sum_i(j_i\pi/L)^2]$. It is a strongly continuous contraction semigroup by Parseval and dominated convergence on the squared coefficients, with kernel $\prod_i K_t(x_i,y_i)$. For initial data smooth and compactly supported in $C$, extend to the cube by the sign of each sorting permutation. This extension is smooth and vanishes near cube walls and collisions. Its product sine coefficients decay faster than any fixed inverse power in each coordinate by repeated integration by parts. Thus the evolved series converges uniformly to these data at time zero, solves the heat equation termwise at positive time, and vanishes on cube walls. It stays alternating by permutation invariance, hence vanishes also on collisions. Splitting the cube integral into its $m!$ ordered chambers and changing variables on each yields exactly the signed permutation sum $D_t$, with one term per chamber and no prefactor. By density the same integral acts on $L^2(C)$: signed extension scales the squared norm by $m!$, which cancels on restriction to this invariant subspace. The resulting operators inherit the semigroup law. Their kernels are continuous for positive time by the Gaussian decay of the series, so equality of the composed and single-step operators implies the displayed identity at every interior pair: otherwise continuous kernels would give different integrals on a small product of balls. Repeated rows or columns, or a row or column at an interval endpoint, give the asserted boundary values.
- [Weak maximum principle for the heat equation](../heat-equation/exists-mem-parabolic-boundary-is-max-on.md): apply the weak maximum principle (rescale time by $\kappa$) to the negative of the smooth-data solution. Nonnegative compactly supported chamber data evolve to nonnegative values, and the same principle applied to both signs gives uniqueness with zero boundary and prescribed continuous initial data whenever a classical solution exists. If $D_t(x,y)<0$ at an interior pair, a nonnegative smooth test function supported near $y$ contradicts that positivity. To pass from nonnegativity to strict positivity, first note that $D_t(x,x)>0$. Its matrix is the Gram matrix of the $m$ vectors $(e^{-\kappa t(k\pi/L)^2/2}e_k(x_i))_{k\ge1}$. They are independent already in the first $m$ coordinates: with $\theta_i=\pi x_i/L$, $\sin(k\theta_i)/\sin\theta_i$ is a polynomial of degree $k-1$ in $\cos\theta_i$ with nonzero leading coefficient, by the sine recurrence. A polynomial of degree below $m$ vanishing at all the distinct $\cos\theta_i$ is zero, and all $\sin\theta_i$ are positive. For any fixed interior $x$, the strictly positive set of $z\mapsto D_{t/2}(x,z)$ is open and dense in $C$. Indeed each sine series converges uniformly on compact sets of complex spatial arguments: the Gaussian in $k$ dominates every $e^{Ak}$. The determinant is therefore entire along any complexified affine line. If it vanished on a real ball in $C$, restriction to a line from that ball to $x$ would give a one-variable entire function zero on an interval and hence everywhere (all Taylor coefficients there vanish). This contradicts the positive diagonal. By symmetry the same holds for $D_{t/2}(z,y)$. Their positive sets meet in a nonempty open set. Integrating their product in the restart identity proves strict positivity for arbitrary ordered $x,y$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.6)–(6.1.9), printed p. 210, for the one-particle Dirichlet sine modes and coefficients. The chamber semigroup, determinant formula with its restart normalization, and strict positivity of all ordered minors are deductions here.
