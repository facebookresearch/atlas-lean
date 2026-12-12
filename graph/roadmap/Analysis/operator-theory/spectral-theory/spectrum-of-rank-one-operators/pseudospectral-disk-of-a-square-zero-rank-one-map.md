# The pseudospectral disk of a square-zero rank-one operator

Let $T$ be a bounded rank-one operator on a separable complex Hilbert space, with $T^2=0$. Write $a=\|T\|>0$. Its spectrum is $\{0\}$, and for $z\ne0$ the exact resolvent norm is

$$
\|(T-zI)^{-1}\|=\frac{2}{\sqrt{a^2+4|z|^2}-a}.
$$

Consequently, for every $\varepsilon>0$ its **closed** $\varepsilon$-pseudospectrum is the disk

$$
\{z\in\mathbb C: |z|\le\sqrt{\varepsilon(a+\varepsilon)}\}.
$$

The disk includes its boundary; its radius is asymptotic to $\sqrt{a\varepsilon}$ as $\varepsilon\downarrow0$.

## Depends on

- [Pseudospectrum](../../../numerical-analysis/stability-of-finite-difference-schemes/pseudospectrum.md): the closed pseudospectrum contains the spectrum and those resolvent points where the inverse norm is at least $1/\varepsilon$.
- [Spectrum of $x \mapsto f(x)\,y$ when $f(y) = 0$](spectrum-smul-right-of-apply-eq-zero.md): the rank-one map can be written $Tx=\ell(x)e$ for a unit range vector $e$ and a nonzero continuous functional $\ell$. Since $T^2=0$, $\ell(e)=0$ and the spectrum is $\{0\}$.

## Proof depends on

- [Square of the operator $x \mapsto f(x)\,y$](smul-right-mul-self.md): with the inner product linear in its second argument, put $f=T^*e/a$. Then $\ell(x)=\langle T^*e,x\rangle$, so $\|T^*e\|=\|\ell\|=a$ and $f\perp e$. Thus $T$ has matrix $\left(\begin{smallmatrix}0&a\\0&0\end{smallmatrix}\right)$ on the orthonormal pair $(e,f)$ and is zero on its orthogonal complement. In particular $(T-zI)^{-1}=-I/z-T/z^2$, as is verified by multiplication.
- [The spectral norm is the largest singular value](../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md): write $r=|z|>0$. On the two-dimensional block of $T-zI$, the squared singular values have sum $2r^2+a^2$ and product $r^4$ (trace and determinant of the Gram matrix). The positive singular values are therefore $(\sqrt{a^2+4r^2}\pm a)/2$: their product is $r^2$ and the sum of their squares is $2r^2+a^2$. The norm of the inverse block is the reciprocal of the smaller one. That singular value is less than $r$, so the inverse on the orthogonal complement, when nonzero, has smaller norm $1/r$. This gives the stated resolvent norm. Its being at least $1/\varepsilon$ is equivalent to $\sqrt{a^2+4r^2}\le a+2\varepsilon$, hence to $r^2\le\varepsilon(a+\varepsilon)$. Adding the spectral point zero completes the disk.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014). The hint to §6.1, Problem 6.4, printed p. 160, gives the inverse of an identity plus a rank-one map; (2.69)–(2.71), printed p. 83, specify the resolvent convention. The singular-value norm identity (6.8) is stated on printed p. 161; proving it is posed as an exercise in Problem 6.6, printed p. 163. The exact norm of the square-zero resolvent and its pseudospectral disk are deductions here from the two-dimensional block, not claims of either exercise.
