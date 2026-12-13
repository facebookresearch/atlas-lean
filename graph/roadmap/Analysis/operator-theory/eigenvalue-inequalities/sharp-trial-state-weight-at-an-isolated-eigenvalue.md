# Sharp lower bound for the weight of a trial state at an isolated eigenvalue

Let $A$ be self-adjoint on a separable complex Hilbert space with spectral measure $P$. Suppose $E$ is an eigenvalue and $\sigma(A)\cap(a,b)=\{E\}$ for real $a<E<b$. Let $u\in D(A)$ be a unit vector with $s=\langle u,Au\rangle\in(a,b)$ and write $v=\|(A-sI)u\|^2$. Then

$$
 \|P(\{E\})u\|^2\ \ge\ \max\!\left\{0,\frac{(s-a)(b-s)-v}{(E-a)(b-E)}\right\}.
$$

This is the best possible lower bound using only $a,b,E,s,v$: for every tuple arising under these hypotheses, a diagonal self-adjoint matrix and unit trial vector with the **same** tuple attain it. In particular, when $v\ge(s-a)(b-s)$ these data do not guarantee any positive weight at $E$, even though $E$ is known to be an eigenvalue.

## Depends on

- [Projection-valued measures on a Hilbert space](../spectral-theory/projection-valued-measures.md): $\mu(B)=\langle u,P(B)u\rangle=\|P(B)u\|^2$ is a probability measure. Its mass at $E$ is the quantity being bounded, not the distance from $s$ to $E$.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the spectral resolution concentrates $\mu$ on $\sigma(A)$. Indeed for a real $t$ in the resolvent set, $\|(A-tI)w\|\ge c\|w\|$ on $D(A)$ with $c=1/\|(A-tI)^{-1}\|>0$. A vector in the spectral range of $(t-c/2,t+c/2)$ lies in $D(A)$ because this interval is bounded, and spectral integration bounds its residual there by $(c/2)\|w\|$. The range is therefore zero. A countable subcover of these intervals suffices on the real resolvent set. The singleton range is exactly the $E$-eigenspace: its vectors have zero residual at $E$, while an eigenvector has $\int(x-E)^2\,d\mu_{w}(x)=0$, so its spectral measure is supported at $E$.
- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-integration-against-a-pvm.md): $\mu$ has mean $s$ and second moment $s^2+v$ since $u\in D(A)$; no $A^2u$ is needed. For $Q(x)=(x-a)(b-x)$ we have $Q(x)\le0$ on the spectrum away from $E$. Integrating gives $(s-a)(b-s)-v=\int Q\,d\mu\le Q(E)\mu(\{E\})$, which proves the bound including its positive part. To prove sharpness, first suppose $\int Q\,d\mu>0$. For $i\in\{a,E,b\}$ put $w_i=\int L_i(x)\,d\mu(x)$ with $L_i(x)=\prod_{j\in\{a,E,b\},\ j\ne i}\frac{x-j}{i-j}$. The weight $w_E=\int Q\,d\mu/Q(E)$ is positive, and $w_a,w_b\ge0$: $(x-E)(x-b)$ and $(x-a)(x-E)$ are nonnegative on the allowed spectrum and their respective denominators are positive. Interpolating $1,x,x^2$ at the three nodes gives $\sum w_i=1$, $\sum i w_i=s$ and $\sum i^2w_i=s^2+v$. Thus the diagonal matrix with eigenvalues $a,E,b$ and coordinates $\sqrt{w_i}$ for its trial vector has precisely the prescribed moments and attains the lower bound. If $v\ge(s-a)(b-s)$, set $y=s+v/(s-a)\ge b$. Place weights $(y-s)/(y-a)$ and $(s-a)/(y-a)$ at $a$ and $y$. Their sum is one, their mean is $s$, and their variance is $(s-a)(y-s)=v$. Use the diagonal matrix with entries $a,E,y$, the square roots of these weights in the first and third coordinates, and zero in the middle. It has the required isolated eigenvalue but the state has no mass there, including in the threshold case $y=b$.

## Related topics

- [Residual bound on the angle to an eigenspace](../../numerical-analysis/eigenvalue-error-bounds/eigenvector-angle-residual-bound.md): bounds the angle using only separation from the remaining eigenvalues; it does not assert this sharp two-sided moment bound.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=154), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.5, Theorem 4.16, (4.48)–(4.49), printed p. 142, for the isolated-level setting and Temple interval for the eigenvalue given a trial expectation and residual. Corollary 3.8, (3.56), printed p. 110, gives spectral concentration; identifying the singleton spectral range with the eigenspace is posed as an exercise in Problem 3.10, printed p. 111. The bound on the spectral **weight** and the moment-matching extremal models are deductions here, not the conclusion of Theorem 4.16.
