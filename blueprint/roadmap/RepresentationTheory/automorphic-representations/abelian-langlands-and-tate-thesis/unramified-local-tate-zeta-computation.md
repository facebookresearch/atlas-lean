# Unramified local Tate zeta computation

Over a non-archimedean local field $F$, for an unramified quasicharacter $\chi$ of $F^\times$ and the indicator function $\mathbf{1}_{\mathcal{O}_F}$, the local Tate zeta integral equals $\mathrm{vol}(\mathcal{O}_F^\times)\,(1 - \chi(\varpi) q^{-s})^{-1}$ on its half-plane of convergence.

Let $F$ be a non-archimedean local field with ring of integers $\mathcal{O}_F$, uniformizer $\varpi \in \mathcal{O}_F$, and finite residue field $\mathbb{F}_q$ of cardinality $q \ge 2$. Let $\chi \colon F^\times \to \mathbb{C}^\times$ be an unramified continuous quasicharacter, meaning $\chi(\mathcal{O}_F^\times) = \{1\}$, with real exponent $\sigma(\chi) = -\log_q \lvert \chi(\varpi) \rvert$. Fix a multiplicative Haar measure $d^\times x$ on $F^\times$ and a nontrivial unitary additive character $\psi$ of $F$ of conductor exponent $c(\psi) \in \mathbb{Z}$ (so $\psi$ is trivial on $\varpi^{c(\psi)}\mathcal{O}_F$ and nontrivial on $\varpi^{c(\psi)-1}\mathcal{O}_F$).

**Lemma (Unramified local Tate integral and $\varepsilon$-factor).**

1. For $\Phi_0 = \mathbf{1}_{\mathcal{O}_F} \in \mathcal{S}(F)$ and every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > -\sigma(\chi)$ (equivalently $\lvert \chi(\varpi) q^{-s} \rvert < 1$),

    $$Z(\Phi_0, \chi, s) = \int_{F^\times} \mathbf{1}_{\mathcal{O}_F}(x)\,\chi(x)\,\lvert x \rvert_F^s\,d^\times x = \mathrm{vol}(\mathcal{O}_F^\times)\,\sum_{n=0}^{\infty} \bigl(\chi(\varpi)\,q^{-s}\bigr)^n = \frac{\mathrm{vol}(\mathcal{O}_F^\times)}{1 - \chi(\varpi)\,q^{-s}}.$$

    In particular, with the normalized measure $\mathrm{vol}(\mathcal{O}_F^\times) = 1$, $Z(\Phi_0, \chi, s) = L(s, \chi)$.
2. Under the self-dual additive Haar measure $dx$ for $\psi$, one has $\mathrm{vol}_{dx}(\mathcal{O}_F) = q^{c(\psi)/2}$ and $\widehat{\Phi_0} = q^{c(\psi)/2} \mathbf{1}_{I}$ where $I = \varpi^{c(\psi)}\mathcal{O}_F$, whence

    $$\varepsilon(s, \chi, \psi) = \chi(\varpi)^{-c(\psi)}\,q^{c(\psi)(s - 1/2)}.$$

    In particular, when $\psi$ is unramified ($c(\psi) = 0$), $\widehat{\Phi_0} = \Phi_0$ and $\varepsilon(s, \chi, \psi) = 1$.

Denominator condition: the geometric series converges absolutely precisely when $\lvert \chi(\varpi) q^{-s} \rvert < 1$, which ensures $1 - \chi(\varpi) q^{-s} \ne 0$; meromorphic continuation extends the rational formula to all $s \in \mathbb{C}$ away from the poles $q^s = \chi(\varpi)$.

## Depends on

- [Local zeta integral](../../../NumberTheory/not-yet-classified/tate-local/local-zeta.md), for the local zeta integral $Z(\Phi_0, \chi, s)$
- [Local L-factor](../../../NumberTheory/not-yet-classified/tate-local/local-lfactor-at.md), for the unramified local $L$-factor $(1 - \chi(\varpi) q^{-s})^{-1}$
- [Local functional equation of Tate's thesis](local-functional-equation-tate-thesis.md), for the local functional equation defining $\varepsilon(s, \chi, \psi)$

## Proof depends on

- [Local zeta integral](../../../NumberTheory/not-yet-classified/tate-local/local-zeta.md), for decomposing $\mathcal{O}_F \setminus \{0\}$ as $\bigsqcup_{n \ge 0} \varpi^n \mathcal{O}_F^\times$
- [Local Fourier transform](../../../NumberTheory/not-yet-classified/tate-local/tate-fourier.md), for computing the Fourier transform $\widehat{\Phi_0}$ of $\mathbf{1}_{\mathcal{O}_F}$
- [Local functional equation of Tate's thesis](local-functional-equation-tate-thesis.md), for reading off $\varepsilon(s, \chi, \psi)$ from the ratio of $Z(\widehat{\Phi_0}, \chi^{-1}, 1-s)$ and $Z(\Phi_0, \chi, s)$

## Sources

- J. T. Tate, "Fourier analysis in number fields, and Hecke's zeta-functions", in *Algebraic Number Theory*, ed. J. W. S. Cassels and A. Fröhlich, Academic Press, 1967, §2.5, pp. 319–321 ([WorldCat](https://search.worldcat.org/title/524720)).
- D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in Mathematics 186, Springer, 1999, §7.1, pp. 255–260 ([DOI](https://doi.org/10.1007/978-1-4757-3085-2)).
- J. Tate, "Number theoretic background", in *Automorphic Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 3–26, §3.2 ([AMS](https://www.ams.org/books/pspum/033.2/)).
