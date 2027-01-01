# Rank-one square-zero resolvent block

Let $T$ be a bounded linear operator with one-dimensional range on a complex Hilbert space $H$, with $T^2=0$. Take the inner product linear in the second argument and put $a=\|T\|>0$. There are orthonormal vectors $e,f$ such that

$$
Tx=a\langle f,x\rangle e\qquad(x\in H).
$$

Thus $Tf=ae$ and $T$ vanishes on $f^\perp$. The spectrum of $T$ is $\{0\}$. For $z\in\mathbb C\setminus\{0\}$ the resolvent is

$$
(T-zI)^{-1}=-z^{-1}I-z^{-2}T.
$$

On $M=\operatorname{span}\{e,f\}$ its matrix in the ordered basis $(e,f)$ is $-z^{-2}\begin{pmatrix}z&a\\0&z\end{pmatrix}$. On $M^\perp$ it is multiplication by $-1/z$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Orthonormal family](../../../hilbert-spaces/separable-hilbert-spaces/orthonormal-family.md)
- [Orthogonal complement in a Hilbert space](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): for a unit vector $e$ spanning the range, the functional $L$ defined by $Tx=L(x)e$ has norm $a$. Its representing vector is $af$ for a unit vector $f$.
- [Square of the operator $x \mapsto f(x)\,y$](smul-right-mul-self.md): $T^2=L(e)T$ forces $L(e)=0$, giving orthogonality. Multiplying the proposed inverse by $T-zI$ in either order gives $I-z^{-2}T^2=I$.
- [Spectrum of $x \mapsto f(x)\,y$ when $f(y) = 0$](spectrum-smul-right-of-apply-eq-zero.md): apply this with the functional $L$ and vector $e$.

## Sources

The block reduction and inverse formula are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), (2.69)–(2.71), printed p. 83 (not read; unverified): the resolvent convention only.
