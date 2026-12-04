# Pivot duality of opposite spectral levels

The original conjugate-first inner product extends continuously to a pivot pairing between $H^{-s}$ and $H^s$. Every bounded complex-linear functional on $H^s$ has a unique representation $\ell(\xi)=\langle v,\xi\rangle_{\mathrm{pivot}}$ with $v\in H^{-s}$, and $\|\ell\|=\|v\|_{-s}$. The representing map is conjugate linear in $v$.

## Proof sketch

On smooth vectors the pairing is $\langle\Lambda^{-s}v,\Lambda^s\xi\rangle_H$. The unitary power shifts extend it to opposite completions. Apply the Hilbert Riesz theorem in $H$ after the shift; uniqueness and the exact dual norm transfer back through the two unitaries.

## Depends on

- [The full Hilbert scale of an invertible spectral operator](invertible-spectral-hilbert-scale.md)
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md)

## Proof depends on

- [Unitary spectral power shifts between scale levels](spectral-scale-power-shift.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, AMS, 2009, checked author edition — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Hilbert-space duality and spectral integration, chapters 1 and 3; the pairing is the direct spectral-weight computation.
- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer, 1976 — [source edition](https://link.springer.com/book/10.1007/978-3-642-66451-9), Weighted-L2 realization of Hilbert norms, Theorem 5.5.3, p.120.
