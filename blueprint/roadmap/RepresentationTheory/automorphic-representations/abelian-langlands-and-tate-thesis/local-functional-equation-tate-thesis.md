# Local functional equation of Tate's thesis

For any local field $F$, continuous quasicharacter $\chi$ of $F^\times$, and nontrivial additive character $\psi$ of $F$, Tate's local zeta integral $Z(f, \chi, s)$ admits a meromorphic continuation to $\mathbb{C}$ satisfying a functional equation relating $Z(f, \chi, s)$ and $Z(\hat{f}, \chi^{-1}, 1-s)$.

Let $F$ be a local field (archimedean or non-archimedean) with normalized absolute value $\lvert \cdot \rvert_F$, let $\psi \colon F \to \mathbb{C}^\times$ be a nontrivial continuous unitary additive character, and let $dx$ be the additive Haar measure on $F$ that is self-dual with respect to $\psi$. Let $d^\times x$ be a multiplicative Haar measure on $F^\times$, and let $\mathcal{S}(F)$ denote the Schwartz–Bruhat space of $F$ (classical Schwartz functions if $F$ is archimedean; locally constant compactly supported functions if $F$ is non-archimedean).

For a continuous quasicharacter $\chi \colon F^\times \to \mathbb{C}^\times$, write $\lvert \chi(x) \rvert = \lvert x \rvert_F^{\sigma(\chi)}$ for a unique real exponent $\sigma(\chi) \in \mathbb{R}$, and define the Fourier transform

$$\hat{f}(y) = \int_F f(x)\,\psi(xy)\,dx, \qquad f \in \mathcal{S}(F).$$

**Theorem (Tate's local functional equation).** For every $f \in \mathcal{S}(F)$:

1. The local zeta integral

    $$Z(f, \chi, s) = \int_{F^\times} f(x)\,\chi(x)\,\lvert x \rvert_F^s\,d^\times x$$

    converges absolutely and defines a holomorphic function of $s$ on the half-plane $\mathrm{Re}(s) > -\sigma(\chi)$.
2. The quotient $Z(f, \chi, s) / L(s, \chi)$ extends to an entire function of $s \in \mathbb{C}$, where $L(s, \chi)$ is the local Tate $L$-factor, and as $f$ varies over $\mathcal{S}(F)$ these quotients span the ring $\mathbb{C}[q^s, q^{-s}]$ (for $F$ non-archimedean with residue cardinality $q$) and contain the constant function $1$.
3. There exists a meromorphic function $\gamma(s, \chi, \psi)$ independent of $f$ and of the scaling of $d^\times x$, and an entire nowhere-vanishing root-number factor $\varepsilon(s, \chi, \psi) = c\,a^{-s}$ (with $c \in \mathbb{C}^\times$, $a > 0$), such that

    $$\frac{Z(\hat{f}, \chi^{-1}, 1 - s)}{L(1 - s, \chi^{-1})} = \varepsilon(s, \chi, \psi)\,\frac{Z(f, \chi, s)}{L(s, \chi)},$$

    equivalently $Z(\hat{f}, \chi^{-1}, 1 - s) = \gamma(s, \chi, \psi)\,Z(f, \chi, s)$ as meromorphic functions on $\mathbb{C}$, with

    $$\gamma(s, \chi, \psi) = \varepsilon(s, \chi, \psi)\,\frac{L(1 - s, \chi^{-1})}{L(s, \chi)}.$$

Boundary and denominator conditions: $\psi$ must be nontrivial so that self-dual Haar measure and $\hat{f}$ are defined; the local $L$-factor $L(s, \chi)$ is nowhere vanishing on $\mathbb{C}$ (being a reciprocal polynomial in $q^{-s}$ in the non-archimedean case and a shifted gamma function in the archimedean case), so the denominators $L(s, \chi)$ and $L(1-s, \chi^{-1})$ never vanish. Replacing $\psi$ by $\psi_a(x) = \psi(ax)$ ($a \in F^\times$) multiplies $\varepsilon(s, \chi, \psi)$ by $\chi(a)\lvert a \rvert_F^{s - 1/2}$.

## Depends on

- [Local zeta integral](../../../NumberTheory/not-yet-classified/tate-local/local-zeta.md), for the local zeta integral
- [Local Fourier transform](../../../NumberTheory/not-yet-classified/tate-local/tate-fourier.md), for the local Fourier transform on Schwartz–Bruhat functions
- [Local L-factor](../../../NumberTheory/not-yet-classified/tate-local/local-lfactor-at.md), for the local $L$-factor $L(s, \chi)$
- [Local gamma factor](../../../NumberTheory/not-yet-classified/tate-local/is-local-gamma-factor.md), for the local $\gamma$-factor
- [Local epsilon factor](../../../NumberTheory/not-yet-classified/tate-local/is-local-epsilon-factor-at.md), for the local $\varepsilon$-factor

## Proof depends on

- [Local zeta integral](../../../NumberTheory/not-yet-classified/tate-local/local-zeta.md), for the integral representation in the convergence half-plane
- [Local Fourier transform](../../../NumberTheory/not-yet-classified/tate-local/tate-fourier.md), for Fourier inversion and Plancherel symmetry on $\mathcal{S}(F)$
- [Local gamma factor from the symmetric functional equation](../../../NumberTheory/not-yet-classified/tate-local/is-local-gamma-factor-div-of-mul-comm.md), for the ratio identity determining $\gamma(s, \chi, \psi)$ from the symmetric pairing
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for uniqueness of Haar measure on $F$ and $F^\times$

## Sources

- J. T. Tate, "Fourier analysis in number fields, and Hecke's zeta-functions" (PhD thesis, Princeton University, 1950), in *Algebraic Number Theory*, ed. J. W. S. Cassels and A. Fröhlich, Academic Press, 1967, pp. 305–347, §2.4–§2.5, Theorem 2.4.1 ([WorldCat](https://search.worldcat.org/title/524720)).
- D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in Mathematics 186, Springer, 1999, Chapter 7, §7.1, Theorem 7-3 and Proposition 7-4 ([DOI](https://doi.org/10.1007/978-1-4757-3085-2)).
- D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55, Cambridge University Press, 1997, §3.1 (Tate's thesis, local functional equation) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
