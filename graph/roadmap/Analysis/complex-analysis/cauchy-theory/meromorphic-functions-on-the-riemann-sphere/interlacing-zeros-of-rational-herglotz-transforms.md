# Interlacing zeros of rational Herglotz transforms vanishing at infinity

Let $F$ be a rational function satisfying $F(\bar z)=\overline{F(z)}$ wherever defined. Assume it is holomorphic on the open upper half-plane, maps that half-plane into itself, and satisfies $\lim_{|z|\to\infty}|zF(z)|=M<\infty$. Such functions are exactly

$$F(z)=\sum_{j=1}^{N}\frac{c_j}{t_j-z},\qquad N\ge1,\quad t_1<\cdots<t_N\text{ real},\quad c_j>0,\quad \sum_{j=1}^{N}c_j=M.$$

Each pole is simple. There is one simple zero in each open gap $(t_j,t_{j+1})$ and no other finite zeros. In the coordinate $w=1/z$ the function also has a simple zero at infinity. In particular the one-pole case has no finite zero.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): the half-plane condition is strict: at every point with positive imaginary part the value also has positive imaginary part.
- [Meromorphic Order At eval div](meromorphic-order-at-eval-div.md): use the quotient of polynomials after canceling common factors; zeros and poles refer to this reduced function.
- [Meromorphic Order At eval div comp inv](meromorphic-order-at-eval-div-comp-inv.md): the order at infinity is the order at zero after substituting the reciprocal coordinate.

## Proof depends on

- [Laurent expansion on an annulus](../laurent-expansion.md): no pole lies in the upper half-plane, and symmetry excludes poles below it. At a real pole $t$ of order $m$, write $F(t+re^{i\theta})=Cr^{-m}e^{-im\theta}+O(r^{1-m})$. The leading coefficient $C\ne0$ is real by symmetry. If $m\ge2$, the leading imaginary part $-C r^{-m}\sin(m\theta)$ has opposite signs on two fixed rays with $0<\theta<\pi$, contradicting positivity for small $r$. If $m=1$, positivity forces $C<0$. Thus the principal part is $c/(t-z)$ with $c=-C>0$.
- [An entire function of sublinear growth is constant](../../entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md): subtract all these principal parts. The difference extends to an entire function and tends to zero at infinity, so it is constant by the sublinear growth criterion and is in fact zero. There must be at least one pole, since the zero function does not map into the open upper half-plane. Conversely, each listed summand has positive imaginary part at $z=x+iy$ for $y>0$, namely $c_jy/|t_j-z|^2$, and respects conjugation. In the reciprocal coordinate the sum is $-w\sum_j c_j+O(w^2)$: this proves both the mass formula and the order at infinity.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/intermediate-value-theorem.md): between two consecutive poles the derivative is $\sum_j c_j/(t_j-x)^2>0$. From the right of the left pole the value tends to $-\infty$; from the left of the right pole it tends to $+\infty$. Continuity and strict increase give exactly one zero, and the positive derivative makes it simple. To the left of all poles every term is positive; to the right every term is negative. Strict positivity of the imaginary part above the axis, and reflection below it, exclude any nonreal zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=140), AMS Graduate Studies in Mathematics 157 (2014), §3.4. The rational classification and zero question are posed as an exercise in Problem 3.26, printed p. 128. The open-half-plane mapping convention and reflection rule are given on p. 119; compare the interlacing question for discrete measures in Problem 3.28, p. 128.
