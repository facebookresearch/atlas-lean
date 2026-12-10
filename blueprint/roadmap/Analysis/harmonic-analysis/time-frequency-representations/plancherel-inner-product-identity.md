# Plancherel inner-product identity on $L^2$

Let $E$ be a finite-dimensional real inner product space equipped with Lebesgue measure normalized so that a unit cube on an orthonormal basis has measure $1$, and let $F$ be a complex Hilbert space. The $L^2$ Fourier transform preserves inner products on $L^2(E, F)$.

Let $\mathcal{F} \colon L^2(E, F) \to L^2(E, F)$ be the unique continuous complex-linear isometry extending the Fourier integral $\mathcal{F}\varphi(w) = \int_E e^{-2\pi i \langle v, w \rangle} \varphi(v)\,dv$ from the dense Schwartz subspace $\mathcal{S}(E, F)$ to $L^2(E, F)$. Then for all $f, g \in L^2(E, F)$,

$$
\langle \mathcal{F} f, \mathcal{F} g \rangle_{L^2(E, F)} = \langle f, g \rangle_{L^2(E, F)}.
$$

The identity holds equally under either convention for which argument of the complex inner product is conjugate-linear, since $\mathcal{F}$ acts on both entries.

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 1, §1.1, Theorem 1.1.2, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Chapter 1, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
