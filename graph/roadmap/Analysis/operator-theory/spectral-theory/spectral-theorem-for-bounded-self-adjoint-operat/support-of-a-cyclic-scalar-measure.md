# The scalar measure of a cyclic vector is supported on the spectrum

Let $T$ be a bounded self-adjoint operator on a nonzero complex Hilbert space $H$, with spectral projections $E(B)$ for Borel sets $B\subseteq\mathbb R$. A vector $v$ is cyclic if the polynomial multiples $p(T)v$, $p\in\mathbb C[t]$, are dense in $H$, and the scalar measure of a vector $w$ is $\mu_w(B)=\|E(B)w\|^2$. Let $v$ be cyclic. Then the closed support of $\mu_v$, the set of real numbers every neighbourhood of which has positive $\mu_v$-measure, is the spectrum $\sigma(T)$. This identifies the spectrum but does not determine the mass of each Borel set.

## Depends on

- [Scalar spectral measure of a vector](exists-spectral-measure.md): the measure on the complex spectrum is viewed on $\mathbb R$ by taking the real coordinate; self-adjointness makes the spectrum real.
- [Spectral theorem for unbounded self-adjoint operators, and trace-class operators](../unbounded-self-adjoint-and-trace-class-operators.md): only its Borel spectral projections are needed here, in the bounded case.

## Proof depends on

- [Spectral coordinates of a cyclic vector](spectral-coordinates-of-a-cyclic-vector.md)
- [Spectrum of a multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm.md): the finite measure is $\sigma$-finite and the bounded symbol is essentially bounded, so the multiplier's spectrum is its essential range.

## Expansion

- Prove that $T$ has the spectrum of multiplication by $t$ on $L^2(\mathbb R,\mu_v)$, the two operators being unitarily equivalent through the [spectral coordinates](spectral-coordinates-of-a-cyclic-vector.md) of $v$.
- Prove that the bounded symbol equal to $t$ on $K=[-\|T\|,\|T\|]$ and to $0$ off $K$ represents the same multiplier, and that its essential range is exactly the closed support of $\mu_v$: the values assigned off $K$ contribute nothing.

## Sources

- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), online edition, version of February 12, 2009 (SHA-256 8dc8de0b58aa0a3fedfe594a345f9b5875322e5526ea581cb640a98d55b82818), read; published as Graduate Studies in Mathematics **99**, AMS, 2009; §3.1, Theorem 3.8, p. 97, which describes the spectrum through the spectral projections of small intervals, and §3.2, (3.62)–(3.63), p. 100, the support of a measure as the spectrum of multiplication by the variable; Teschl does not state the claim above for a cyclic vector of $T$, which combines these with the cyclic coordinates of (3.33)–(3.34), p. 93.
- F. Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–19, §1.7, Proposition 1.55(c), p. 68, which states the claim for a cyclic vector of a bounded self-adjoint operator and refers to [Lev] for its proof.
