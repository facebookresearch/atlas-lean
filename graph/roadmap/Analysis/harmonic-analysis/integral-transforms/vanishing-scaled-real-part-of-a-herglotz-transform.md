# The height-scaled real part of a Herglotz transform vanishes everywhere on the boundary

Let $F$ be holomorphic on the open upper half-plane with positive imaginary part. Write its real-line representation as

$$F(z)=a+bz+\int_{\mathbb R}\left(\frac{1}{t-z}-\frac{t}{1+t^2}\right)d\mu(t),$$

where $a\in\mathbb R$, $b\ge0$ and $\mu$ is a positive Borel measure with $\int_{\mathbb R}(1+t^2)^{-1}d\mu(t)<\infty$. At every real $x$, including every atom of $\mu$,

$$\lim_{y\downarrow0}y\,\operatorname{Re}F(x+iy)=0.$$

No boundary limit of the unscaled real part is assumed.

## Depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md): $a$, $b$ and $\mu$ are the real-line representing data of $F$.
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the representing measure is on the Borel sets of the real line.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the compensated complex kernel is integrated as a single function; the two summands need not separately be integrable.

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): fix $x$ and use the finite measure $d\nu(t)=(1+t^2)^{-1}d\mu(t)$. With $z=x+iy$, the height-scaled integral is the integral against $\nu$ of $K_y(t)=y(1+tz)/(t-z)$. For $t\ne x$ this tends to zero. At $t=x$ the kernel equals $i(1+x^2)-xy$, so its real part tends to zero there too. To dominate it, write $K_y(t)=yz+y(1+z^2)/(t-z)$. For $0<y\le1$, $|t-z|\ge y$ and $|z|\le|x|+1$, giving a constant bound depending only on $x$. This constant is integrable against $\nu$, so dominated convergence applies to $\operatorname{Re}K_y$ on the whole line. Finally the affine term contributes $y(a+bx)\to0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=141), AMS Graduate Studies in Mathematics 157 (2014), §3.4. The vanishing limit is posed as an exercise in Problem 3.32, printed p. 129. The real-line representation and weighted mass condition are Theorem 3.20, (3.94)–(3.95), p. 121. The proof above works with the finite weighted measure.
