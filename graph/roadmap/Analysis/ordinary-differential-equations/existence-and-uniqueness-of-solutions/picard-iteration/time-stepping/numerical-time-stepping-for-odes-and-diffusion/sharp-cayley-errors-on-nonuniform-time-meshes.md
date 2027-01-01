# Sharp Cayley errors on nonuniform time meshes

Fix $T>0$. For a self-adjoint, possibly unbounded generator $A$ on a complex Hilbert space, approximate $u'=-iAu$ through time $T$ by midpoint steps on a finite mesh $h_j>0$, $\sum_j h_j=T$. Write

$$R_h(A)=(I-ihA/2)(I+ihA/2)^{-1},\quad Q_{\mathbf h}(A)=\prod_j R_{h_j}(A),\quad K=\sum_j h_j^3,\quad H=\max_j h_j.$$

For $s\ge0$ use the domain norm $\|v\|_s=\|(I+A^2)^{s/2}v\|$. Let $E_s(\mathbf h)$ be the supremum over self-adjoint $A$ of the error norm from that domain to the ambient Hilbert space. The universal error is exactly

$$E_s(\mathbf h)=\sup_{r\ge0}\frac{2|\sin(\tfrac12\sum_j f(h_j r))|}{(1+r^2)^{s/2}},\qquad f(x)=x-2\arctan(x/2).$$

One fixed multiplication operator realizes this norm formula for **all** meshes and all $s$. In particular $E_0=2$ for every mesh, although for each fixed $A$ the products converge strongly to $e^{-iTA}$ as $H\to0$.

**Fractional regularity, $0<s<3$.** Set $b_j=h_j/K^{1/3}$, rearranged in decreasing order and padded by zeros. On any refining sequence ($H\to0$, no nesting required), take any subsequence on which $b_j\to c_j$ for each $j$. The limiting sequence is nonnegative and nonincreasing, with $\sum c_j^3\le1$. Define

$$\Phi_c(x)=\sum_j f(c_jx)+\frac{x^3}{12}\left(1-\sum_j c_j^3\right),\qquad C_s(c)=\max_{x>0}\frac{2|\sin(\Phi_c(x)/2)|}{x^s}.$$

Then $E_s/K^{s/3}\to C_s(c)$ along that subsequence. **Every** subsequential constant of a given sequence comes from such a coordinate limit, and every indicated profile $c$ is attainable by some sequence of meshes of duration $T$. The smallest limiting constant is $C_s((1,0,\ldots))$, with just one dominant normalized step; the largest is $C_s(0)$, when all normalized steps vanish. These are the only respective extremal profiles. Every intermediate constant occurs. In particular the rate $K^{s/3}$ is sharp even without a step-ratio bound.

**Saturation, $s\ge3$.** Independently of the limiting mesh profile,

$$\frac{E_s(\mathbf h)}K\ \longrightarrow\ \frac1{12}\sup_{r\ge0}\frac{r^3}{(1+r^2)^{s/2}}\qquad(H\to0).$$

The supremum on the right before multiplication by $1/12$ equals one at $s=3$. At $s>3$ it is attained at $r=\sqrt{3/(s-3)}$. For equal steps $K=T^3/N^2$; equal steps give the diffuse profile $c=0$, not the only possible profile on a nonuniform mesh.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md) gives the self-adjoint, possibly unbounded generator $A$ and its domain.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md) defines $e^{-iTA}$, $(I+A^2)^{s/2}$ and the resolvents in $R_h(A)$ on an arbitrary complex Hilbert space.
- [The unitary exponential of a self-adjoint operator](../../../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md) gives the exact evolution $e^{-iTA}$ of $u'=-iAu$, with the sign convention used here; the statement takes the same spectral-calculus definition without its separability assumption.
- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../../../../operator-theory/symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): at $s=1$ the domain norm $\|\cdot\|_s$ is the graph norm of $A$; for other $s$ the weight $(1+r^2)^{s/2}$ is the one fixed above.

## Proof depends on

- [Runge–Kutta steps on the test equation multiply by a rational stability function](../../../../../numerical-analysis/discretization-of-differential-equations/implicit-runge-kutta-methods/stability-function-of-a-runge-kutta-method.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Norm of a multiplication operator on L²](../../../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm.md)
- [Mean value theorem for real functions](../../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- a page stating that the multiplication operator by the coordinate $r$ on $L^2((0,\infty))$, on its maximal domain, is self-adjoint and that its Borel functional calculus is multiplication by the function;
- a page on the midpoint phase $f(x)=x-2\arctan(x/2)$: $f'(x)=x^2/(4+x^2)$, $f(x)/x^3$ strictly decreasing on $x>0$, and $0\le x^3/12-f(x)\le x^5/80$ for $x\ge0$;
- a page stating $\sin t\ge t-t^3/6$ for $t\ge0$;
- a page on the limiting constants $C_s(c)$: continuity under coordinatewise convergence of the profile, the inequalities $f\le\Phi_c\le x^3/12$, and realization of every profile by meshes of duration $T$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=103), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.6, (2.105), printed pp. 91–92, for the Cayley transform; §5.1, Theorem 5.1(i), printed pp. 145–146, for the unitary group. The main result is derived here.
