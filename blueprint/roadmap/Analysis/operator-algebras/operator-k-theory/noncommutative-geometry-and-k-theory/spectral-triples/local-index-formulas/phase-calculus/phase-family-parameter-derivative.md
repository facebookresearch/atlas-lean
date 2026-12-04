# Differentiation of the phase family on fixed spectral levels

For every real $s$ and $\varepsilon>0$, $t\mapsto D_t$ is continuously differentiable on $[0,1]$ as a map into bounded operators $H^{s+1+\varepsilon}\to H^s$, with one-sided endpoint derivatives. Its derivative is $\dot D_t=-D_t\log\Lambda$, and this core operator has full-scale order at most $1-t+\varepsilon$ with uniform bounds in $t$.

## Proof sketch

Differentiate the scalar multiplier $\operatorname{sgn}(x)x^{1-t}$. The first and second parameter derivatives add fixed logarithmic powers; a smaller positive part of the stated epsilon controls them uniformly after the fixed $1+\varepsilon$ input shift. Spectral norm calculus bounds the Taylor remainder and the derivative difference. This proves norm differentiability on fixed levels and gives the sharper moving-order bound by power shifts and the logarithm estimate.

## Depends on

- [The spectral phase operator family](phase-dirac-operator-family.md)
- [Analytic order on all real spectral levels](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-spectral-analytic-order.md)

## Proof depends on

- [Logarithmic spectral powers have arbitrarily small positive order](spectral-logarithm-order.md)
- [Unitary spectral power shifts between scale levels](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/spectral-scale-power-shift.md)
- [The spectral-integral norm identity](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/spectral-integral-norm-identity.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Derivative of the phase path before Lemma 7.10 and logarithm estimate in Remark 7.11, p.114; fixed-level differentiability follows from the stated spectral multiplier bounds.
