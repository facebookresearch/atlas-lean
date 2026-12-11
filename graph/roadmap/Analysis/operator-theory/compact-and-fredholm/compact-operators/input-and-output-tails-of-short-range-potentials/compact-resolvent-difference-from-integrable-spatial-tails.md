# Compact resolvent difference from integrable spatial tails

Let $H_0=-\Delta$ in complex $L^2(\mathbb R^n)$, with domain $H^2(\mathbb R^n)$, and $R_0(z)=(H_0-zI)^{-1}$. Let $V$ be a real potential multiplier with $D(H_0)\subseteq D(V)$ and $\|Vu\|_2\le a\|H_0u\|_2+b\|u\|_2$ on $D(H_0)$ for some $0\le a<1$, $b\ge0$. Suppose $V$ is short range: one of the two exterior free-resolvent tails is integrable in radius at one free resolvent point. Let $H=H_0+V$ on $H^2(\mathbb R^n)$. At each $z\in\rho(H)\cap\rho(H_0)$ the difference $(H-zI)^{-1}-(H_0-zI)^{-1}$ is compact. Consequently $\sigma_{\rm ess}(H)=[0,\infty)$, where the essential spectrum excludes isolated eigenvalues of finite multiplicity.

## Depends on

- [Short-range condition from exterior resolvent tails](short-range-condition-from-exterior-resolvent-tails.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../../../not-yet-classified/finite-rank-closure/is-compact-operator-iff-mem-topological.md)

## Proof depends on

- [Equivalence of input and output tail integrability](equivalence-of-input-and-output-tail-integrability.md): use integrability on the output side at the common point. These tail norms are nonincreasing in radius since the exterior projections are nested.
- [Bounded inverse theorem](../../../bounded-operators/bounded-inverse-theorem.md): the two self-adjoint graph domains coincide with equivalent graph norms, and their resolvents map boundedly into this domain. The free resolvent maps boundedly into the Sobolev space of order two.
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): restrict the free resolvent output to a ball and use local compact embedding; multiplying by the interior indicator and extending by zero in $L^2$ preserves compactness. This checks the localized-resolvent input obtained from Lemma 7.21 in the text.
- [Compact operators as a closed star ideal](../../../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md): the bounded left factor preserves compactness, and a norm limit of compact operators is compact.
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/hilbert-adjoint-operator.md): for real $V$, the adjoint of the bounded product $V R_H(\bar z)$ extends $R_H(z)V$ from the multiplier domain. Use that bounded extension on the localized compact products.

## Expansion

Attach the common-domain self-adjointness and second resolvent identity (Theorem 6.4 and Lemma 6.5), and the unbounded Weyl essential-spectrum implication and free spectral threshold (Theorems 6.19 and 7.17).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=302), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.3, Lemma 12.8, its proof and the essential-spectrum conclusion, pp. 289–290; §6.1, Theorem 6.4 and Lemma 6.5, (6.5), p. 159; Weyl’s criterion for compact resolvent differences, Theorem 6.19, (6.35)–(6.36), pp. 171–172; free spectrum (7.33), p. 198.
