# Sharp coercivity of the gradient and divergence energy with and without fixed boundary values

Let $\Omega\subset\mathbb R^n$ be nonempty, bounded and open, $n\ge2$. For real $\alpha,\beta$ write $Q(M)=\alpha|M|^2+\beta(\operatorname{tr}M)^2$ on real $n\times n$ matrices, with $|M|$ the Frobenius norm. For a vector field $u$, $Du$ denotes its full Jacobian, not its symmetrized gradient. The best constant $c$ in $\int_\Omega Q(Du)\,dx\ge c\int_\Omega |Du|^2\,dx$ is

$$
 c=\begin{cases}
 \alpha+\min(0,\beta),&u\in H^1_0(\Omega;\mathbb R^n),\\
 \alpha+n\min(0,\beta),&u\in H^1(\Omega;\mathbb R^n).
 \end{cases}
$$

Both constants are attained by fields with nonzero gradient. The first is also the minimum of $Q(M)/|M|^2$ over nonzero rank-one matrices, the second the minimum over all nonzero matrices. Thus $Q$ is rank-one convex and Morrey quasiconvex exactly when the first constant is nonnegative; ordinary convexity requires the second to be nonnegative. For example in two dimensions $\alpha=1$, $\beta=-3/4$ give strict coercivity relative to the gradient for zero boundary values but a negative energy for some unrestricted fields.

## Depends on

- [Jacobian matrix](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): the row and column convention gives $(Du)_{ij}=\partial_j u_i$ and $\operatorname{div}u=\operatorname{tr}Du$.
- [Rank-one convex functions on 2×2 matrices](is-rank-one-convex.md): test convexity on affine lines of rank-one direction, using the same definition in dimension $n$ as on $2\times2$ matrices.
- [Morrey quasiconvex functions on 2×2 matrices](is-morrey-quasiconvex.md): the test is $\int_\Omega Q(M+Dv)\,dx\ge |\Omega|Q(M)$ for constant $M$ and every smooth compactly supported variation $v$; here matrices and vectors have size $n$.

## Proof depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md): for compactly supported smooth $u$, integrate by parts twice and commute mixed derivatives to obtain $\int \partial_i u_i\,\partial_j u_j=\int \partial_j u_i\,\partial_i u_j$. Summing gives $\int(|Du|^2-|\operatorname{div}u|^2)=\sum_{i<j}\int|\partial_j u_i-\partial_i u_j|^2$. Density in $H^1_0$ passes this identity to all zero-boundary fields. The ratio $\int|\operatorname{div}u|^2/\int|Du|^2$ therefore lies in $[0,1]$. Both endpoints occur: choose a nonzero smooth scalar bump $\psi$ in a ball inside $\Omega$. Its gradient has symmetric Jacobian and gives ratio one; the field $(\partial_2\psi,-\partial_1\psi,0,\ldots,0)$ has divergence zero and gives ratio zero (choose a radial bump so both fields have nonzero gradients). Minimizing $\alpha+\beta r$ over these possible ratios $0\le r\le1$ gives the first constant. For the Morrey test the terms linear in $Dv$ integrate to zero since every entry has integral zero. Thus its excess over $|\Omega|Q(M)$ is exactly $\int Q(Dv)$, and the same compactly supported witnesses prove necessity.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): $|\operatorname{tr}M|^2\le n|M|^2$ by applying Cauchy–Schwarz to $M$ and the identity matrix. For unrestricted fields the affine maps $u(x)=x$ and $u(x)=x_2e_1$ have trace-squared ratios $n$ and zero, respectively. This proves the second constant. On rank-one matrices $M=a b^{\mathsf T}$ the ratio is $(a\cdot b)^2/(|a|^2|b|^2)$, with endpoints one for parallel directions and zero for perpendicular directions. On a matrix line $M+tD$ the quadratic coefficient in $t$ is $Q(D)$, so its sign for rank-one, respectively all, directions is exactly the corresponding convexity test.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=322), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.2, Example 10.4.2(a)–(c), (10.4.12)–(10.4.18), printed pp. 312–313. The worked example specifies the full-gradient and divergence functional with an overall factor $1/2$ and derives its stationarity and boundary equations. The sharp constants for twice that functional and the convexity comparisons above are deductions, not boundary conditions asserted by Ivrii.
