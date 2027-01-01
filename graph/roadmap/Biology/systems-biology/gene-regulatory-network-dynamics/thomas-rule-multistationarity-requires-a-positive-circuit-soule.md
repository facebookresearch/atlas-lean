# Thomas' rule: multistationarity requires a positive circuit

Let $\Omega = \prod_{i=1}^n \Omega_i \subseteq \mathbb{R}^n$ be a product of intervals and $F : \Omega \to \mathbb{R}^n$ differentiable, with Jacobian $J(a)$. The interaction graph $G(a)$ has vertices $1, \dots, n$ and an edge $j \to i$ with the sign of $\partial F_i/\partial x_j(a)$ when this entry is nonzero; a circuit is positive if the product of its signs is positive, and a zero $a$ of $F$ is nondegenerate if $\det J(a) \ne 0$ (Soulé 2003, Sections 1.2 and 2). Soulé proves Thomas' conjecture (Theorem 1): if $\Omega$ is open and $F$ has at least two nondegenerate zeros in $\Omega$, then $G(a)$ contains a positive circuit for some $a \in \Omega$. The proof reduces to Theorem 1′, that if all principal minors of $-J(a)$ are nonnegative for every $a$ then $-F$ has at most one nondegenerate zero: the maps $-F + \lambda x$, $\lambda > 0$, have Jacobians with positive principal minors, hence are univalent by the theorem of Gale and Nikaidô, and a degree argument (Proposition 1) then excludes two nondegenerate zeros.

## Expansion

1. Model. Let $F$ be differentiable on a product of nonempty real intervals. Apply the signed matrix interaction graph construction to the Jacobian at each point, and use the circuit sign and nondegenerate-zero definitions to specify the conclusion and the zero hypothesis. Thomas' rule here requires the product to be open.
2. Determinant and sign. Apply the hooping expansion to $A=-J(a)$ to expand the principal minors of $-J(a)$ using $G(-J(a))$. Apply the no-positive-circuit lemma instead to $A=J(a)$: it is the absence of positive circuits in $G(J(a))$ that makes the principal minors of $-J(a)$ nonnegative.
3. Diagonal regularization and univalence. Use Soulé's equation (4) to justify why adding $\lambda$ times the identity matrix, for $\lambda>0$, turns nonnegative principal minors into positive ones. Give the Gale–Nikaidô theorem that a differentiable map on a product of open intervals with all principal minors of its Jacobian positive everywhere is injective.
4. Degree and genetic-network interpretation. For Proposition 1, justify the nonzero local degree at an isolated nondegenerate zero and its preservation under a sufficiently small linear shift. Two such zeros would force zeros of the same shifted map in two disjoint neighborhoods, contradicting injectivity. The linked nonnegative-minor uniqueness theorem gives the resulting bound on nondegenerate zeros; together with item 2, it yields Thomas' rule by contraposition. Explain that the zeros of $F$ are the constant solutions of $\dot x=F(x)$, and that multiple stationary states model differentiation in this setting. The positive circuit is a necessary condition under the theorem's hypotheses, not a sufficient condition for differentiation.

## Depends on

- [Signed hooping of a matrix](signed-matrix-hooping.md)
- [Jacobian](../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/thomas-rule/jacobian.md)
- [Has Positive Circuit](../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/thomas-rule/has-positive-circuit.md)
- [Is Nondegenerate Zero](../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/thomas-rule/is-nondegenerate-zero.md)

## Proof depends on

- [No positive circuit implies nonnegative principal minors of the negated matrix](no-positive-circuit-nonnegative-minors.md)
- [Nonnegative principal minors force at most one nondegenerate zero](../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/thomas-rule/eq-of-principal-minors-nonneg.md)

## Sources

- C. Soulé, Graphic requirements for multistationarity, ComPlexUs 1 (2003), 123–133, Theorem 1, Theorem 1′ and Proposition 1. <https://arxiv.org/abs/q-bio/0403033>
- Original result: D. Gale and H. Nikaidô, The Jacobian matrix and global univalence of mappings, Math. Ann. 159 (1965), 81–93. <https://doi.org/10.1007/bf01360282> The univalence statement used follows Soulé, Section 3.2.
