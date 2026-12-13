# Sharp backward Euler error for heat semigroups

Let $A$ be a nonnegative self-adjoint operator on a separable complex Hilbert space, possibly unbounded. For $t>0$ and an integer $n\ge1$, compare $n$ backward Euler steps of length $t/n$ for $u'=-Au$ with the exact evolution:

$$
 D_n(t)=\left[(I+(t/n)A)^{-1}\right]^n-e^{-tA}.
$$

Let $x_n$ be the unique positive solution of $(n+1)\log(1+x_n/n)=x_n$. Then

$$
 D_n(t)\ge0,\qquad \|D_n(t)\|\le \frac{x_ne^{-x_n}}{n}<\frac{2e^{-2}}{n}.
$$

The first upper bound is attained in operator norm by $A=-\Delta$ on $L^2(\mathbb R^d)$, $d\ge1$, for **every** $t>0$ and $n$. Moreover $x_n\to2$. Hence $2e^{-2}$ is the least constant $C$ such that $\|D_n(t)\|\le C/n$ for all $A,t,n$ as above, although the bound with this single constant is strict at each finite $n$. No graph norm or additional regularity of the initial vector is required.

## Depends on

- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): the exponential and the bounded inverse in each time step are defined on the whole Hilbert space by spectral integration. Positivity of the error means its quadratic form is nonnegative for every input.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): let $P$ be the spectral resolution of $A$. Nonnegativity implies $P(( -\infty,0))=0$: on the range for $[-k,-1/k]$, $k\ge1$, all vectors are in $D(A)$ and have quadratic form at most $-\|u\|^2/k$, so each such range is zero. For $h=t/n>0$, the spectral multiplier $(1+h\lambda)^{-1}$ on $[0,\infty)$ indeed inverts $I+hA$: its product with $\lambda$ is bounded, so its range lies in $D(A)$, and multiplication gives the inverse identities on their respective domains. Consequently the one-step equation $(I+hA)u_{j+1}=u_j$ makes the error a bounded spectral multiplier with scalar value $f_n(t\lambda)$, where $f_n(x)=(1+x/n)^{-n}-e^{-x}$.
- [The implicit Euler method is A-stable](../../../../numerical-analysis/linear-multistep-methods/absolute-stability-and-a-stability/implicit-euler-is-a-stable.md): the implicit Euler factor for scalar decay is $1/(1+h\lambda)$. To find its error rather than just its stability, note $f_n(x)\ge0$ for $x\ge0$ since $\log(1+x/n)\le x/n$. The derivative $e^{-x}-(1+x/n)^{-n-1}$ has the sign of $q_n(x)=(n+1)\log(1+x/n)-x$. Here $q_n(0)=0$, $q_n^\prime(x)=(1-x)/(n+x)$, and $q_n(x)\to-\infty$ as $x\to\infty$. Hence there is exactly one positive root $x_n$, and it maximizes $f_n$. At that root $(1+x_n/n)^{-n-1}=e^{-x_n}$ gives $f_n(x_n)=x_ne^{-x_n}/n$. The spectral norm bound follows by integrating $|f_n(t\lambda)|^2$ against a unit vector’s spectral measure. To compare the constants, pair $y$ and $2-y$ in the integral for $q_n(2)$: its value is $\int_0^1(1-y)[(n+y)^{-1}-(n+2-y)^{-1}]\,dy>0$. Thus $x_n>2$ and $x_ne^{-x_n}<2e^{-2}$. For each fixed $b>2$, dominated convergence gives $nq_n(b)=\int_0^b (1-y)n/(n+y)\,dy\to b-b^2/2<0$. Eventually $2<x_n<b$, proving $x_n\to2$.
- [Fourier realization of the negative Laplacian](../../../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): for the free Laplacian the Fourier multiplier of $D_n(t)$ is $f_n(t|\xi|^2)$. Its maximum is $f_n(x_n)$ and every neighborhood of a point with $t|\xi|^2=x_n$ contains a positive-measure set of frequencies where the multiplier is arbitrarily close to that maximum. Taking unit Fourier data supported on such a bounded set gives equality of the operator norm with $f_n(x_n)$, without claiming an eigenvector at the maximum. Thus even for this single generator and any one $t>0$, $n\|D_n(t)\|\to2e^{-2}$, proving optimality of the uniform constant.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=210), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.6, (3.51), printed p. 109, for spectral resolution; §7.3, (7.31)–(7.32) and Theorem 7.17, (7.33), printed p. 198, for the free Laplacian, its Fourier realization and spectrum. The backward Euler error, its maximizing frequency parameter, and the finite-step and uniform sharp constants are deductions here, not statements of those theorems.
