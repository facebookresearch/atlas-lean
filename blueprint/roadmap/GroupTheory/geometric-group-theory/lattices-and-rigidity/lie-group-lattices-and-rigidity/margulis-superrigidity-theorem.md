# Margulis superrigidity theorem

A homomorphism with Zariski-dense, unbounded image from an irreducible lattice in a higher-rank semisimple Lie group into a simple real or complex algebraic group extends to a continuous homomorphism of the ambient group.

**Theorem (Margulis Superrigidity, 1975).** Let $G$ be a connected, center-free semisimple real Lie group with no compact factors and $\operatorname{rank}_{\mathbb{R}}(G) \ge 2$, and let $\Gamma \le G$ be an irreducible lattice. Let $F \in \{\mathbb{R}, \mathbb{C}\}$, let $\mathbf{H}$ be a connected, center-free, simple algebraic group defined over $F$, and let $\rho : \Gamma \to \mathbf{H}(F)$ be a homomorphism whose image is Zariski dense in $\mathbf{H}$ and not precompact in $\mathbf{H}(F)$. Then $\rho$ extends uniquely to a continuous homomorphism $\widetilde{\rho} : G \to \mathbf{H}(F)$ with $\widetilde{\rho}|_\Gamma = \rho$.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Borel density theorem](borel-density-theorem.md)

## Proof depends on

- [Borel density theorem](borel-density-theorem.md)
- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)

## Expansion

Decompose Margulis's ergodic-theoretic proof into four major pillars:

1. **Moore ergodicity and amenability of minimal parabolic $P \le G$**: by Moore's ergodicity theorem and amenability of the solvable minimal parabolic subgroup $P$, the action $\Gamma \curvearrowright G / P$ is ergodic and amenable (in Zimmer's sense).
2. **Measurable equivariant boundary map (Furstenberg–Margulis; Oseledets)**: using amenability of the action on $G / P$, Zariski density of $\rho(\Gamma)$, and the Oseledets multiplicative ergodic theorem to construct a measurable $\Gamma$-equivariant map $\phi : G / P \to \mathbf{H}(F) / \mathbf{Q}(F)$ into a projective flag variety of $\mathbf{H}$.
3. **Higher-rank algebraicity of $\phi$**: exploiting $\operatorname{rank}_{\mathbb{R}}(G) \ge 2$ (commuting split tori and nontrivial unipotent centralizers in $G$) together with algebraic-hull ergodicity to prove that $\phi$ coincides almost everywhere with a **rational** map (hence impossible when $F$ is non-Archimedean and $G$ is connected real, yielding boundedness of $\rho(\Gamma)$ in case (2)).
4. **Extension from rational boundary map to $\widetilde{\rho} : G \to \mathbf{H}(F)$**: lifting the rational $\Gamma$-equivariant map on $G / P$ to a continuous homomorphism on $G$ extending $\rho$.

## Sources

- G. A. Margulis, *Discrete Subgroups of Semisimple Lie Groups*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 17, Springer, 1991, [DOI 10.1007/978-3-642-51445-6](https://doi.org/10.1007/978-3-642-51445-6), Chapter VII, Theorem 5.6.
- Robert J. Zimmer, *Ergodic Theory and Semisimple Groups*, Monographs in Mathematics 81, Birkhäuser, 1984, [DOI 10.1007/978-1-4684-9488-4](https://doi.org/10.1007/978-1-4684-9488-4), Chapter 5, Theorem 5.1.2.
- Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, ISBN 978-0-9865716-0-2, [publisher](https://deductivepress.ca/), Chapter 16, Theorem 16.1.4.
