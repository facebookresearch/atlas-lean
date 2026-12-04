# Tensor-functor extensions correspond to odd square roots

Let $F:\mathcal C\to\mathcal D$ be additive symmetric monoidal and $\omega$ symmetric. The groupoid of additive symmetric monoidal extensions $F^*:\mathcal C^*\to\mathcal D$, with transformations restricting to identity on $F$, is equivalent to the groupoid of $(\eta,\eta\otimes\eta\xrightarrow{\sim}F\omega)$ with $\tau_{\eta,\eta}=-1$.

## Proof sketch

An extension sends the formal odd generator to $\eta$ and its square comparison to the required isomorphism. Conversely send $(M^0,M^1)$ to $F(M^0)\oplus(F(M^1)\otimes\eta)$ and use the specified square isomorphism on odd-odd products. The symmetry sign and ordinary coherence give monoidal coherence. Natural transformations are determined by their value on the odd generator, yielding the stated inverse groupoid functors.

## Depends on

- [Coherence of the omega-twisted tensor product](omega-twisted-monoidal-coherence.md)
- [The formal odd square root of omega](odd-square-root.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 2.2 and §2.4, p. 332 (arXiv v2 Proposition 2.6)..
