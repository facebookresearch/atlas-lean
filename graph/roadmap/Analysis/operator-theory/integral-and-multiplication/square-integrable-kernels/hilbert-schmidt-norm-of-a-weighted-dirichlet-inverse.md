# Exact Hilbert–Schmidt norm of a weighted interval Dirichlet inverse

Let $A=-d^2/dx^2$ on $L^2(0,1)$ with domain $D(A)=\{u\in H^2(0,1):u(0)=u(1)=0\}$, over the real or complex scalars. For a scalar measurable function $q$, finite almost everywhere, let $M_q$ be multiplication on its maximal domain, and put $w(x)=x(1-x)$. The following are equivalent:

1. The actual product $M_qA^{-1}$ is defined on every vector of $L^2(0,1)$.
2. $wq\in L^2(0,1)$.
3. $M_qA^{-1}$ is an everywhere-defined Hilbert–Schmidt operator.

In this case its squared Hilbert–Schmidt norm is exactly

$$
\|M_qA^{-1}\|_{\mathrm{HS}}^2=\frac13\int_0^1 x^2(1-x)^2|q(x)|^2\,dx.
$$

In particular it is $1/90$ for $q=1$. Every such $q$ has relative operator bound zero: for each $\varepsilon>0$ there is a finite $C_\varepsilon$ with $\|qu\|_2\le\varepsilon\|Au\|_2+C_\varepsilon\|u\|_2$ for all $u\in D(A)$.

## Depends on

- [Green's kernel of the Dirichlet Laplacian on $[0, 1]$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md): the inverse on the interval integrates against $G(x,t)=\min(x,t)(1-\max(x,t))$. The multiplier domain consists of exactly the functions $u$ with $qu\in L^2$.
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): the boundary conditions are value traces, not derivative traces.

## Proof depends on

- [The space $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/l2-unit-interval.md): testing the product on the constant input $2$ gives the output $qw$, since $-w^{\prime\prime}=2$ and $w$ vanishes at both ends. Existence on all inputs therefore implies condition 2. For the converse, split the row integral of $|G(x,t)|^2$ at $t=x$. Its left part is $(1-x)^2x^3/3$, its right part $x^2(1-x)^3/3$, and their sum is $w(x)^2/3$.
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): the product kernel $K(x,t)=q(x)G(x,t)$ is now square-integrable, with squared norm $\|wq\|_2^2/3$. Its operator is exactly the actual product: for every input the Green integral represents $A^{-1}f$, and multiplication by $q$ gives the kernel integral, which is in $L^2$. The isometry for the Hilbert–Schmidt norm gives the formula. For real scalars use the same row identity and Parseval on a real orthonormal basis (or complexify: its real basis remains a complex basis with unchanged column norms). Condition 3 implies 1 by definition. At $q=1$ integrate $x^2-2x^3+x^4$ and divide by three.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): truncate $q_N=q\,1_{\{|q|\le N\}}$. The weighted $L^2$ norm of $q-q_N$ tends to zero, so the operator norm of $M_{q-q_N}A^{-1}$ tends to zero by the Hilbert–Schmidt estimate. Choose $N$ making that norm at most $\varepsilon$, apply it to $Au$, and use $\|q_N u\|_2\le N\|u\|_2$. This yields the relative bound without assuming $q\in L^2$ near the endpoints.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Problems 6.2–6.3, printed p. 160, and §6.3, Lemma 6.10, (6.16), p. 164. The endpoint-weight characterization of relative boundedness is posed as an exercise in Problem 6.3. The exact weighted Hilbert–Schmidt norm and the extension of the zero-bound conclusion from square-integrable to endpoint-weighted potentials are deductions obtained by integrating the squared Green kernel.
