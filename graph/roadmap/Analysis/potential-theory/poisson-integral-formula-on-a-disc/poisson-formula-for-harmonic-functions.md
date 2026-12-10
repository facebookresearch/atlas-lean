# Poisson integral formula for a harmonic function on a disc

Let $c\in\mathbb C$, let $R>0$, and write $D=\{z\in\mathbb C:|z-c|<R\}$. Suppose $u:\mathbb C\to\mathbb R$ is continuous on the closed disc $\overline D$ and harmonic in $D$: in real coordinates it is twice continuously differentiable there and satisfies $u_{xx}+u_{yy}=0$. For $0\le t\le 2\pi$, put $\zeta(t)=c+Re^{it}$. At each $w\in D$ the boundary values of $u$ determine its value by

$$
u(w)=\frac{1}{2\pi}\int_0^{2\pi}
\frac{R^2-|w-c|^2}{|\zeta(t)-w|^2}\,u(\zeta(t))\,dt.
$$

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 4, §4.7, Poisson Integral Formula for Harmonic Functions 4.7.8, p. 29; Definition 4.7.2, p. 25, for the Poisson kernel. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003075635id_/https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf).
- Ash and Novinger, same edition, chapter 1, §1.6, Definition 1.6.1, p. 8, for harmonicity in plane coordinates. [Original chapter](https://faculty.math.illinois.edu/~r-ash/CV/CV1.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003092452id_/https://faculty.math.illinois.edu/~r-ash/CV/CV1.pdf).

## Related topics

- [Poisson Integral](poisson-integral.md)
- [Dirichlet problem on a disc](dirichlet-problem-poisson-extension.md): starts with boundary data and constructs a harmonic extension.
