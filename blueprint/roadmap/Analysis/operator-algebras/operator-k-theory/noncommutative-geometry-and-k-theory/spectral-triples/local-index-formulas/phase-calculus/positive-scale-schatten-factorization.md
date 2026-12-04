# Schatten factorization of a positive smoothing bound

Let the residue data have analytic-dimension bound $d$. If $a>0$, $1\le p<\infty$ and $ap>d$, and if $T:H_\infty\to H_\infty$ extends boundedly from $H$ to $H^a$, then $T\in S_p(H)$ and

$$\|T\|_{S_p}\le\|\Lambda^{-a}\|_{S_p}\|\Lambda^aT\|.$$

In particular $[F,b]\in S_p(H)$ for $b\in A$ whenever $p\ge1$ and $p>d$.

## Proof sketch

The finite-analytic-dimension hypothesis for the identity gives $\operatorname{Tr}(\Lambda^{-ap})<\infty$. Factor $T=\Lambda^{-a}(\Lambda^aT)$ and apply the bounded-multiplier ideal estimate for the Schatten class. The endpoint phase commutator has the positive smoothing bound with $a=1$. The stated Banach-exponent range avoids using an undeclared quasi-Schatten convention.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [Schatten ideals and their norm conventions](../../../../../../operator-theory/spectral-theory/schatten-operator-ideals.md)
- [The full Hilbert scale of an invertible spectral operator](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/invertible-spectral-hilbert-scale.md)

## Proof depends on

- [Unitary spectral power shifts between scale levels](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/spectral-scale-power-shift.md)
- [The phase commutator has order minus t](phase-dirac-commutator-order.md)
- [A finite analytic dimension bound](../differential-calculus/finite-analytic-dimension.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Finite analytic dimension, Definition 4.8, p.94; phase endpoint, Theorem 7.12, pp.115–116.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, AMS, 2009, checked author edition — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Trace/Schatten ideal estimates in section 6.3, pp.139–144.
