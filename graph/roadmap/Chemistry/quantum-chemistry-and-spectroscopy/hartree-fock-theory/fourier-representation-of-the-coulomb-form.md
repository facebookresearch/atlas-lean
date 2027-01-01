# Fourier representation of the Coulomb form

**Lemma (Cancès, Deleurence, and Lewin, Section 1, p. 2, Eq. (1.2)).** Let $f,g\in L^1(\mathbb R^3)\cap L^{6/5}(\mathbb R^3)$ be real functions. Use the unitary Fourier transform $\widehat h(k)=(2\pi)^{-3/2}\int_{\mathbb R^3}e^{-ik\cdot x}h(x)\,dx$ for $h=f,g$ and $k\in\mathbb R^3$. The Coulomb integral is absolutely convergent and satisfies

$$
D(f,g):=\iint_{\mathbb R^3\times\mathbb R^3}\frac{f(x)g(y)}{|x-y|}\,dx\,dy
=4\pi\int_{\mathbb R^3}\frac{\overline{\widehat f(k)}\,\widehat g(k)}{|k|^2}\,dk.
$$

## Sources

- Éric Cancès, Amélie Deleurence, and Mathieu Lewin, *A new approach to the modeling of local defects in crystals: the reduced Hartree–Fock case*, Communications in Mathematical Physics 281 (2008), 129–177, [doi:10.1007/s00220-008-0481-x](https://doi.org/10.1007/s00220-008-0481-x). See [arXiv:math-ph/0702071v3](https://arxiv.org/abs/math-ph/0702071v3), Section 1, p. 2, Eq. (1.2), for the identity on $L^{6/5}(\mathbb R^3)$. Applying its physical-space formula to $|f|$ and $|g|$ gives absolute convergence.
