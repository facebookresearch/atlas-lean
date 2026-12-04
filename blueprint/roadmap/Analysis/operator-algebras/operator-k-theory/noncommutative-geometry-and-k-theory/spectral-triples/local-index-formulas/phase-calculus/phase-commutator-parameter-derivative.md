# Differentiation of phase commutators with an order margin

For $a\in A$, real $s$ and $\varepsilon>0$, $t\mapsto[D_t,a]$ is continuously differentiable on $[0,1]$ in bounded operators $H^{s+\varepsilon}\to H^s$, with one-sided endpoint derivatives. Its derivative is $[\dot D_t,a]$. That derivative has full-scale order at most $-t+\varepsilon$, uniformly in $t$ at each level.

## Proof sketch

Differentiate the two-term fractional commutator formula on the fixed spaces. The Cauchy remainder and its parameter derivatives are dominated by an integrable resolvent bound with logarithmic factors; reserve a smaller positive order margin inside epsilon for the fixed-level convergence. On the core, $[\dot D_t,a]=-[D_t,a]\log\Lambda-D_t[\log\Lambda,a]$. The two terms have orders $-t+\varepsilon$ and $-t$ respectively, using the logarithm, phase-commutator and logarithm-commutator bounds. Density identifies the derivative with the bounded extension.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [The spectral phase operator family](phase-dirac-operator-family.md)
- [Analytic order on all real spectral levels](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-spectral-analytic-order.md)

## Proof depends on

- [Uniform fractional-power commutator estimates](fractional-power-commutator-bound.md)
- [The logarithm commutator loses one order](spectral-logarithm-commutator.md)
- [The phase commutator has order minus t](phase-dirac-commutator-order.md)
- [Differentiation of the phase family on fixed spectral levels](phase-family-parameter-derivative.md)
- [Logarithmic spectral powers have arbitrarily small positive order](spectral-logarithm-order.md)
- [Composition of full-scale analytic orders](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-scale-order-composition.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Cauchy power-commutator proof, pp.96–97,101, and the dot-D commutators used in Lemma 7.10, pp.114–115; the fixed epsilon margin is explicit.
