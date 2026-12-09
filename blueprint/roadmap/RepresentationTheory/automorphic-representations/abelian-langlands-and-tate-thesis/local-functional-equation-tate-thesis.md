# Local functional equation of Tate's thesis

For any finite-place completion $F = K_v$ of a number field $K$, continuous quasicharacter $\chi$ of $F^\times$, and nontrivial additive character $\psi$ of $F$, Tate's local zeta integral $Z(f, \chi, s)$ admits a meromorphic continuation to $\mathbb{C}$ satisfying a functional equation relating $Z(f, \chi, s)$ and $Z(\hat{f}, \chi^{-1}, 1-s)$.

Let $K$ be a number field, let $v$ be a finite place, and let $F = K_v$ be its non-archimedean completion of characteristic $0$, equipped with its Borel measurable structure and locally compact topology. Its residue field has cardinality $q = N(v)$, and its normalized absolute value is the Haar-scaling modulus $\lvert \cdot \rvert_F$. Let $\psi \colon F \to \mathbb{C}^\times$ be a nontrivial continuous unitary additive character, and let $dx$ be the additive Haar measure on $F$ that is self-dual with respect to $\psi$. Let $d^\times x = t\,dx/\lvert x\rvert_F$ on $F^\times$, where $t>0$ is arbitrary; in the chosen measure convention this is $t\,\mathrm{mulMeasure}(dx)$. Let $\mathcal{S}(F)$ denote the Schwartz–Bruhat space of $F$, the locally constant compactly supported functions on $F$.

For a continuous quasicharacter $\chi \colon F^\times \to \mathbb{C}^\times$, write $\lvert \chi(x) \rvert = \lvert x \rvert_F^{\sigma(\chi)}$ for a unique real exponent $\sigma(\chi) \in \mathbb{R}$, and define the Fourier transform

$$\hat{f}(y) = \int_F f(x)\,\psi(xy)\,dx, \qquad f \in \mathcal{S}(F).$$

Self-duality is expressed by $\widehat{\widehat f}(x)=f(-x)$ for every $f\in\mathcal{S}(F)$. The Fourier transform preserves $\mathcal{S}(F)$.

**Theorem (Tate's local functional equation).** For every $f \in \mathcal{S}(F)$ and every positive multiplicative-measure scale $t$:

1. The local zeta integral

$$Z_t(f, \chi, s) = \int_{F^\times} f(x)\,\chi(x)\,\lvert x \rvert_F^s\,d^\times x$$

converges absolutely and defines a holomorphic function of $s$ on the half-plane $\mathrm{Re}(s) > -\sigma(\chi)$. These assertions also hold for $\chi^{-1}$ on $\mathrm{Re}(s)>\sigma(\chi)$.

2. The quotient $Z_t(f, \chi, s) / L(s, \chi)$ extends to an entire function of $s \in \mathbb{C}$, where $L(s, \chi)$ is the local Tate $L$-factor, and as $f$ varies over $\mathcal{S}(F)$ these quotients span the ring $\mathbb{C}[q^s, q^{-s}]$ and contain the constant function $1$. The same assertions hold for $\chi^{-1}$.

Write these entire extensions as $A_t(f,s)$ and $B_t(f,s)$ for $\chi$ and $\chi^{-1}$, respectively. They agree with the corresponding integral quotients in their convergence half-planes and satisfy

$$A_t(f,s)=tA_1(f,s),\qquad B_t(f,s)=tB_1(f,s).$$

We use complex-valued representatives of meromorphic functions. The representative $L_{\mathrm{at}}(s,\chi)$ supplied by the local $L$-factor definition uses totalized inversion and takes the value $0$ at a pole. The continued integrals are represented by

$$Z_t^{\mathrm{cont}}(f,\chi,s)=A_t(f,s)L_{\mathrm{at}}(s,\chi),$$

and analogously by $B_t(f,s)L_{\mathrm{at}}(s,\chi^{-1})$ for the inverse character. Each representative is meromorphic and agrees with its integral in its convergence half-plane.

3. There exists a meromorphic function $\gamma(s, \chi, \psi)$ independent of $f$ and of the scaling of $d^\times x$, and an entire nowhere-vanishing root-number factor $\varepsilon(s, \chi, \psi) = c\,a^{-s}$ (with $c \in \mathbb{C}^\times$, $a > 0$), such that

$$\frac{Z_t(\hat{f}, \chi^{-1}, 1 - s)}{L(1 - s, \chi^{-1})} = \varepsilon(s, \chi, \psi)\,\frac{Z_t(f, \chi, s)}{L(s, \chi)},$$

where each fraction denotes its entire extension, including at $L$-factor poles. Thus the equation holds pointwise for every $s\in\mathbb C$ as

$$B_t(\hat f,1-s)=\varepsilon(s,\chi,\psi)A_t(f,s).$$

Equivalently,

$$Z_t^{\mathrm{cont}}(\hat{f}, \chi^{-1}, 1 - s) = \gamma(s, \chi, \psi)\,Z_t^{\mathrm{cont}}(f, \chi, s)$$

as meromorphic functions on $\mathbb{C}$, with

$$\gamma(s, \chi, \psi) = \varepsilon(s, \chi, \psi)\,\frac{L(1 - s, \chi^{-1})}{L(s, \chi)}.$$

These meromorphic equalities mean equality on a punctured neighborhood of every parameter. The gamma/$L$-factor identity also holds pointwise whenever both $L$-factor representatives are nonzero. On the simultaneous convergence strip

$$-\sigma(\chi)<\mathrm{Re}(s)<1-\sigma(\chi),$$

the factors satisfy the local gamma- and epsilon-factor predicates defined using the convergent integrals.

Boundary and denominator conditions: $\psi$ must be nontrivial and $dx$ must be self-dual. For both $\chi$ and $\chi^{-1}$, the reciprocal $L$-factor is entire, and the $L$-factor representative is nonzero on a punctured neighborhood of every parameter. Each $L$-factor is nonzero in its character's convergence half-plane; both denominators are therefore nonzero in the simultaneous convergence strip. Global pointwise nonvanishing of the totalized representative is not asserted at poles.

The statement restricts to finite-place completions of number fields, an explicit instance of non-archimedean local fields of characteristic $0$.

## Expansion

Statement prerequisites:

- [Local zeta integral](../../../NumberTheory/not-yet-classified/tate-local/local-zeta.md), for the local zeta integral
- [Local Fourier transform](../../../NumberTheory/not-yet-classified/tate-local/tate-fourier.md), for the local Fourier transform on Schwartz–Bruhat functions
- [Local L-factor](../../../NumberTheory/not-yet-classified/tate-local/local-lfactor-at.md), for the local $L$-factor $L(s, \chi)$
- [Local gamma factor](../../../NumberTheory/not-yet-classified/tate-local/is-local-gamma-factor.md), for the local $\gamma$-factor
- [Local epsilon factor](../../../NumberTheory/not-yet-classified/tate-local/is-local-epsilon-factor-at.md), for the local $\varepsilon$-factor

Proof prerequisites:

- [Local zeta integral](../../../NumberTheory/not-yet-classified/tate-local/local-zeta.md), for the integral representation in the convergence half-plane
- [Local Fourier transform](../../../NumberTheory/not-yet-classified/tate-local/tate-fourier.md), for Fourier inversion and Plancherel symmetry on $\mathcal{S}(F)$
- [Local gamma factor from the symmetric functional equation](../../../NumberTheory/not-yet-classified/tate-local/is-local-gamma-factor-div-of-mul-comm.md), for the ratio identity determining $\gamma(s, \chi, \psi)$ from the symmetric pairing
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for uniqueness of Haar measure on $F$ and $F^\times$

## Sources

- J. T. Tate, "Fourier analysis in number fields, and Hecke's zeta-functions" (PhD thesis, Princeton University, 1950), in *Algebraic Number Theory*, ed. J. W. S. Cassels and A. Fröhlich, Academic Press, 1967, pp. 305–347, §2.4–§2.5, Theorem 2.4.1.
- D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in Mathematics 186, Springer, 1999, Chapter 7, §7.1, Theorem 7-3 and Proposition 7-4 ([DOI](https://doi.org/10.1007/978-1-4757-3085-2)).
- D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55, Cambridge University Press, 1997, §3.1 (Tate's thesis, local functional equation) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
