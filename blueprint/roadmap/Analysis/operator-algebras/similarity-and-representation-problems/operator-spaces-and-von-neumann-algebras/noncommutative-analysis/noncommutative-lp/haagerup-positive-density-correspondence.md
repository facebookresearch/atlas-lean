# Positive predual functionals and Haagerup densities

For the normalized continuous core of M, ω↦h_ω gives an order bijection from M_*+ to all
positive τ-measurable h with θ_t(h)=e^{−t}h, including proper supports. It preserves
positive addition and scalar multiplication. Its inverse is ω_h(x)=τ(h^{1/2}e_h x e_h
h^{1/2}), x∈M_+, with $e_h=1_{[1,\exp(1)]}(h)$.

## Proof sketch

The finite logarithmic-window tail formula makes ω_h a bounded normal positive
functional. Average shifted windows under the dual action: each positive spectral value
lies in a window for a parameter interval of length one, so the dual weight of ω_h is
τ(h^{1/2}(·)h^{1/2}). The dual-weight correspondence and trace Radon–Nikodym uniqueness
then identify the inverse and show additivity/homogeneity on the positive cone. A dual
weight itself generally takes infinite values on nonzero elements of M, so it is not
restricted directly to recover ω. The window has dual-Haar length one under the
explicitly fixed Lebesgue dual parameter normalization.

## Depends on

- [The continuous core of a weight](../../modular-theory/tomita-modular-operators/crossed-products-and-connes-invariants/continuous-core.md)
- [The canonical trace of the continuous core](../../modular-theory/weights-and-gns-constructions/continuous-core-canonical-trace.md)
- [Dual weights on crossed products](../../modular-theory/weights-and-gns-constructions/von-neumann-dual-weight.md)
- [τ-measurable affiliated operators](tau-measurable-operator.md)

## Proof depends on

- [Radon–Nikodym densities relative to a trace](../../modular-theory/weights-and-gns-constructions/semifinite-trace-radon-nikodym.md)
- [Correspondence for dual-invariant weights](../../modular-theory/weights-and-gns-constructions/dual-weight-correspondence.md)
- [Normalization of positive core eigenoperators](positive-core-eigenoperator-tail.md)

## Sources

- Uffe Haagerup, Marius Junge and Quanhua Xu, A reduction method for noncommutative Lp-spaces and applications, Transactions of the American Mathematical Society 362 (2010), 2125–2165 — [checked edition](https://arxiv.org/abs/0806.3635), §1.2 density/eigenoperator correspondence and L₁-predual construction, equations (1.12)–(1.13), pp.4–6.
- Thierry Fack and Hideki Kosaki, Generalized s-numbers of τ-measurable operators, Pacific Journal of Mathematics 123 (1986), 269–300 — [checked edition](https://msp.org/pjm/1986/123-2/pjm-v123-n2-p03-s.pdf), §1.6, pp.272–273.
- Thierry Fack and Hideki Kosaki, Generalized s-numbers of τ-measurable operators, Pacific Journal of Mathematics 123 (1986), 269–300 — [checked edition](https://msp.org/pjm/1986/123-2/pjm-v123-n2-p03-s.pdf), Lemma 1.7 and its spectral-tail proof, pp.273–274; Definition 2.1 printed p. 273.
