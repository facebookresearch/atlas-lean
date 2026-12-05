# A residue isomorphism with flat target becomes a completion isomorphism

Let $(R,\mathfrak m)$ be a complete regular Noetherian local ring. Let $f:N\to N′$ be a map of $R$-modules with $N′$ flat. If $(R/\mathfrak m)\otimes_R f$ is an isomorphism, then $L_0 f$ is an isomorphism. There is no flatness or finite-generation assumption on $N$.

## Proof sketch

Right exactness and derived Nakayama kill the completed cokernel, proving surjectivity. The target L0N′ is flat by flat completion. Tensoring the complete kernel sequence by R/m is therefore exact on the left. The assumed residue isomorphism and quotient comparison make the kernel residue zero. The kernel is complete, so derived Nakayama kills it.

## Depends on

- [Regular local ring](../../../../../../RingTheory/local-rings/regular-local-rings/regular-local-ring.md)
- [Derived maximal-ideal completion of modules](../../../../../../RingTheory/local-rings/adic-completion/derived-completion-of-regular-local-modules.md)
- [The derived-complete module reflector over a regular local ring](../../../../../../RingTheory/local-rings/adic-completion/regular-local-derived-completion-reflector.md)
- [module](../../../../../../Algebra/modules/module.md)

## Proof depends on

- [completion residue quotient comparison](completion-residue-quotient-comparison.md)
- [derived completion nakayama](derived-completion-nakayama.md)
- [flat modules have pro free completion](flat-modules-have-pro-free-completion.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Lemma A.8 and complete proof, p. 2119.
