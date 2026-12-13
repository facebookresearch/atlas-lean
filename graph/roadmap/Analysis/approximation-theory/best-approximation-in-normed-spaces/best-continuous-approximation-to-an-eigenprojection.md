# Best continuous approximation to an eigenspace projection

Let $A$ be a possibly unbounded self-adjoint operator on a nonzero separable complex Hilbert space. For $a\in\mathbb R$, let $P_a$ be the orthogonal projection onto $\ker(A-aI)$, and approximate $P_a$ in operator norm by the operators $f(A)$ with $f:\mathbb R\to\mathbb C$ bounded and continuous. Then

$$
\min_{f\in C_b(\mathbb R;\mathbb C)}\|P_a-f(A)\|=
\begin{cases}
\tfrac12,&a\text{ is an eigenvalue and an accumulation point of }\sigma(A),\\
0,&\text{otherwise}.
\end{cases}
$$

At an isolated eigenvalue a continuous cutoff gives $P_a$ exactly. At a point which is not an eigenvalue, even a point of the continuous spectrum, the zero function is exact. At a nonisolated eigenvalue the constant function $1/2$ is optimal, and every minimizer must take the value $1/2$ at $a$.

## Depends on

- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/projection-valued-measures.md): write $E$ for the spectral measure of $A$. The singleton projection $E(\{a\})$ is $P_a$.
- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): $f(A)$ is the bounded spectral integral for $f$. The competitor $f$ is not required to have $f(a)=1$.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../operator-theory/spectral-theory/separable-unbounded-spectral-multiplication.md): in a finite-measure multiplication model $A=M_h$, the eigenspace at $a$ consists exactly of functions supported on $\{h=a\}$. The spectrum is the essential range of $h$: if a neighborhood of $\lambda$ has null preimage, multiplication by $1/(h-\lambda)$ is a bounded inverse into $D(A)$, since $h/(h-\lambda)$ is also essentially bounded. Otherwise normalized indicators of $\{|h-\lambda|<\varepsilon\}$ give unit vectors in $D(A)$ with residual at most $\varepsilon$, ruling out a bounded inverse. By a countable interval base, $h\in\sigma(A)$ almost everywhere. Thus if $a$ is isolated in the spectrum, a continuous tent equal to one at $a$ and vanishing outside an isolating interval agrees with $\mathbf1_{\{a\}}$ on the spectrum. If $a$ is not an eigenvalue the singleton projection vanishes.
- [Norm of an L² multiplication operator with measurable multiplier](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md): the error norm is the essential supremum of $|\mathbf1_{\{h=a\}}-f(h)|$. At a nonisolated eigenvalue, $\{h=a\}$ has positive measure, so this norm is at least $|1-f(a)|$. For each $\lambda\in\sigma(A)\setminus\{a\}$, arbitrarily small neighborhoods of $\lambda$ avoiding $a$ have positive-measure preimages. Continuity then bounds the same norm below by $|f(\lambda)|$. Taking such $\lambda$ tending to $a$ gives the second bound $|f(a)|$. The larger of the two bounds is at least $1/2$ by the triangle inequality. For a minimizer with error $1/2$, $f(a)$ must lie in both closed disks of radius $1/2$ centered at $0$ and $1$; they meet only at $1/2$. Conversely the constant $1/2$ has error exactly $1/2$ in the multiplication model.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=122), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.7 and Corollary 3.8, (3.55)–(3.56), printed p. 110, for detection and support of the spectrum by spectral projections. The equality of the range of the singleton projection with the full eigenspace is posed as an exercise in Problem 3.10, printed p. 111. In §4.1, (4.3) shows that vectors in the range are eigenvectors, and (4.4)–(4.5) give the strong resolvent approximation, printed p. 132. For the operator norm as the essential supremum of a bounded multiplier, see the multiplication-operator example following (2.15), §2.2, printed pp. 66–67. The minimum over all bounded continuous spectral multipliers and the value forced at a nonisolated eigenvalue are deductions here from those spectral facts.
