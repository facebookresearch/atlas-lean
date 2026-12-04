# A compact-resolvent operator has a gap and a bounded partial inverse

For densely defined self-adjoint D with compact resolvent on a complex Hilbert space H, let K be the spectral projection onto kerD. There is ε>0 with $\sigma(D)\cap(-\varepsilon,\varepsilon)\subset\{0\}$. For the bounded real Borel function g equal to0 on |x|<ε and to1/x on |x|≥ε, the operator G=g(D) satisfies

$$G(H)\subset\operatorname{Dom}(D), DG=I-K, GD=I-K\text{ on Dom}(D),\|G\|\le\varepsilon^{-1}.$$

In particular ranD=kerD^⊥ is closed and kerD is finite dimensional.

## Proof sketch

The spectral window for [−1,1] is finite dimensional and reduces D. On its kernel complement W, the restriction is an injective finite-dimensional map with bounded inverse S_W, including the zero map when W=0. Choose $\varepsilon=1/(1+\|S_W\|)$; this is positive and at most1, with no division by zero. The remaining spectral region has |x|>1, so the combined lower bounds give the gap. The scalar products xg(x) equal1 off the kernel spectrum and0 at zero. Their boundedness and the exact spectral-domain formula show that G maps every vector into DomD and give both product equations. They identify the range and its closed orthogonal complement; finiteness of K is already the compact-resolvent kernel theorem.

## Depends on

- [Finite spectral windows for a compact-resolvent operator](../compact-resolvents/compact-resolvent-spectral-windows.md)
- [The isolated smooth kernel projection](../compact-resolvents/compact-resolvent-kernel-projection.md)

## Proof depends on

- [Exact domains of products of real spectral integrals](../spectral-integral-product-domain.md)
- [The spectral-integral norm identity](../spectral-integral-norm-identity.md)
- [Bounded inverse theorem](../../../bounded-operators/bounded-inverse-theorem.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem6.6 finite-window/finite-eigenspace argument, p.136, together with Lemma3.5 and exact product domains, p.94. The partial inverse is the stated bounded spectral function.
