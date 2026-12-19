# High-energy asymptotics of the Weyl coefficient

**Lemma (Teschl, §9.4, Lemma 9.19, p. 239).** Let $A$ be a real separated self-adjoint realization of $-u''+qu$ on $(a,b)$ with $q$ real and locally integrable and $a$ finite and regular. At $a$ impose $\cos\alpha\,u(a)-\sin\alpha\,u'(a)=0$, where $0\le\alpha<\pi$. For nonreal $z$, let $u_b(z,\cdot)$ be a nonzero solution of $-u''+qu=zu$ that is square integrable near $b$ and satisfies the right boundary condition of $A$ when required. Define the Weyl coefficient by

$$m_{b,\alpha}(z)=\frac{\cos\alpha\,u_b'(z,a)+\sin\alpha\,u_b(z,a)}{\cos\alpha\,u_b(z,a)-\sin\alpha\,u_b'(z,a)},$$

where the prime denotes the spatial derivative. For each $\varepsilon>0$, as $|z|\to\infty$ in the nonreal sector $\varepsilon|\operatorname{Re}z|\le |\operatorname{Im}z|$,

$$m_{b,\alpha}(z)=\begin{cases}-\cot\alpha+\dfrac{1}{\sin^2\alpha\,\sqrt{-z}}+O(|z|^{-1}),&0<\alpha<\pi,\\ -\sqrt{-z}+O(1),&\alpha=0.\end{cases}$$

Here $\sqrt{-z}$ is the square root with positive real part.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, Weyl coefficient (9.52), p. 235, and §9.4, square-root convention, p. 238, and Lemma 9.19, (9.80), p. 239.
