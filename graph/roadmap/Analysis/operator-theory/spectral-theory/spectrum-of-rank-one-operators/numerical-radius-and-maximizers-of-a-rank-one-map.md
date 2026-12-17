# Numerical radius of a rank-one operator and all its maximizing vectors

Let $a,b$ be nonzero vectors in a complex Hilbert space with inner product linear in the second argument, and set $Tx=\langle b,x\rangle a$. Its numerical radius is

$$
w(T)=\frac{\|a\|\|b\|+|\langle a,b\rangle|}{2}.
$$

Put $u=a/\|a\|$, $v=b/\|b\|$, and $c=|\langle u,v\rangle|$. If $c>0$, choose the unique unimodular $\zeta$ for which $\langle u,\zeta v\rangle=c$. The maximizing unit vectors are exactly the unit multiples of $(u+\zeta v)/\sqrt{2(1+c)}$. If $c=0$, they are exactly $(\eta u+\theta v)/\sqrt2$ for arbitrary unimodular $\eta,\theta$. Consequently $\|T\|=2w(T)$ precisely when $T^2=0$; the factor two is attained by nonzero operators already on $\mathbb C^2$.

## Depends on

- [Numerical radius](../numerical-range-and-numerical-radius/numerical-radius.md): the modulus of the diagonal inner product on unit vectors is independent of which argument is used for $Tx$.

## Proof depends on

- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): writing $P_u,P_v$ for the orthogonal projections onto the two lines, for each unit $x$ the quotient $|\langle x,Tx\rangle|/(\|a\|\|b\|)$ is $|\langle u,x\rangle||\langle v,x\rangle|$. This is at most $\langle x,(P_u+P_v)x\rangle/2$, with equality exactly when the two factors coincide.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): when $0<c<1$, the orthogonal vectors $u+\zeta v$ and $u-\zeta v$ have eigenvalues $1+c$ and $1-c$ for $P_u+P_v$ by direct substitution. On their orthogonal complement the sum is zero. Its quadratic form therefore attains its maximum only on the top line, where the two factors indeed agree. For $c=1$ the two aligned vectors coincide and the sum is $2P_u$, giving the same conclusion. For $c=0$ the sum is the projection onto the span: equality requires $x$ to lie in that span and its two coordinates to have equal modulus, hence both moduli are $1/\sqrt2$. Cauchy–Schwarz gives $\|T\|\le\|a\|\|b\|$ with equality on $v$.
- [Square of the operator $x \mapsto f(x)\,y$](smul-right-mul-self.md): $T^2=\langle b,a\rangle T$, so the norm-radius inequality is sharp exactly in the square-zero case. Such a nonzero example is obtained by taking two orthogonal unit basis vectors.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=38), AMS Graduate Studies in Mathematics 157 (2014), §0.3, Problem 0.23, printed p. 26, and §5.2, (5.15)–(5.16), p. 151. The comparison between the norms of a bounded sesquilinear form and its diagonal is posed as an exercise in Problem 0.23. The exact rank-one formula, its maximizing vectors and the sharpness criterion are deductions for a single term of (5.15).
