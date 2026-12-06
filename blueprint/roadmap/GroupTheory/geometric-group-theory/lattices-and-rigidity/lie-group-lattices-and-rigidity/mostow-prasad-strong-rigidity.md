# Mostow–Prasad strong rigidity theorem

If $\Gamma_1 \le G_1$ and $\Gamma_2 \le G_2$ are irreducible lattices in connected center-free semisimple real Lie groups with no compact factors and $G_1 \not\cong \mathrm{PSL}_2(\mathbb{R})$, then every abstract group isomorphism $\varphi : \Gamma_1 \xrightarrow{\sim} \Gamma_2$ extends uniquely to a Lie group isomorphism $\Phi : G_1 \xrightarrow{\sim} G_2$.

**Theorem (Mostow, 1973; Prasad, 1973; Margulis, 1975).** Let $G_1$ and $G_2$ be connected, center-free semisimple Lie groups with no nontrivial compact factors, and let $\Gamma_1 \le G_1$ and $\Gamma_2 \le G_2$ be **irreducible** lattices. Assume that $G_1 \not\cong \mathrm{PSL}_2(\mathbb{R})$. Then every abstract group isomorphism $\varphi : \Gamma_1 \xrightarrow{\sim} \Gamma_2$ extends to a **unique** Lie group isomorphism $\Phi : G_1 \xrightarrow{\sim} G_2$ (with $\Phi|_{\Gamma_1} = \varphi$).

**Geometric form (hyperbolic $n$-manifolds, $n \ge 3$).** When $\Gamma_1, \Gamma_2$ are torsion-free lattices, any isomorphism between the fundamental groups $\pi_1(M_1) \cong \pi_1(M_2)$ of two complete finite-volume locally symmetric spaces $M_i = \Gamma_i \backslash G_i / K_i$ (in particular, two finite-volume hyperbolic $n$-manifolds of dimension $n \ge 3$, or higher-rank irreducible locally symmetric spaces with $G_1 \not\cong \mathrm{PSL}_2(\mathbb{R})$) is induced by an isometry $M_1 \xrightarrow{\sim} M_2$ (up to rescaling each irreducible factor). By contrast, for $G_1 = \mathrm{PSL}_2(\mathbb{R})$, a closed orientable surface of genus $g \ge 2$ admits a $(6g - 6)$-dimensional Teichmüller space of non-isometric hyperbolic structures with isomorphic fundamental groups.

## Expansion

Decompose the proof into four major stages:

1. **Pseudo-isometry / quasi-isometry lift**: lifting the homotopy equivalence $M_1 \simeq M_2$ (with cusp truncation in the nonuniform rank-$1$ case; Prasad 1973) to a $\varphi$-equivariant quasi-isometry $\tilde{f} : X_1 \to X_2$ between the symmetric spaces $X_i = G_i / K_i$.
2. **Boundary extension to the Furstenberg / visual boundary**: extending $\tilde{f}$ to a $\varphi$-equivariant homeomorphism $\partial \tilde{f} : \partial X_1 \to \partial X_2$ (a quasiconformal map on $S^{n-1} = \partial \mathbb{H}^n$ in the rank-$1$ hyperbolic case, or a Tits-building isomorphism at infinity in the higher-rank cocompact case; Mostow 1973).
3. **Ergodicity and conformal / algebraic rigidity**: using ergodicity of $\Gamma_1$ on the boundary (via Moore's ergodicity theorem) and Rademacher's differentiability theorem (rank $1$) or the Fundamental Theorem of Projective Geometry / Tits' building rigidity (higher rank) to show $\partial \tilde{f}$ is induced by a Lie group isomorphism $\Phi : G_1 \xrightarrow{\sim} G_2$.
4. **Higher-rank nonuniform lattices via superrigidity (Margulis 1991, Ch. VII)**: for nonuniform irreducible lattices with $\operatorname{rank}_{\mathbb{R}}(G_1) \ge 2$, extending $\varphi$ and $\varphi^{-1}$ directly from Margulis's superrigidity theorem, with uniqueness following from Borel density.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Borel density theorem](borel-density-theorem.md)
- [Group isomorphism](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Mostow Rigidity Theorem](../../../../Geometry/riemannian-geometry/mostow-rigidity-theorem/mostow-rigidity.md)

## Proof depends on

- [Borel density theorem](borel-density-theorem.md)
- [Mostow Rigidity Theorem](../../../../Geometry/riemannian-geometry/mostow-rigidity-theorem/mostow-rigidity.md)

## Sources

- G. D. Mostow, *Strong Rigidity of Locally Symmetric Spaces*, Annals of Mathematics Studies 78, Princeton University Press, 1973, [publisher catalog](https://press.princeton.edu/books/paperback/9780691081366/strong-rigidity-of-locally-symmetric-spaces).
- Gopal Prasad, *Strong rigidity of $\mathbb{Q}$-rank $1$ lattices*, Inventiones Mathematicae 21 (1973), 255–286, [DOI 10.1007/BF01418789](https://doi.org/10.1007/BF01418789).
- G. A. Margulis, *Discrete Subgroups of Semisimple Lie Groups*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 17, Springer, 1991, [DOI 10.1007/978-3-642-51445-6](https://doi.org/10.1007/978-3-642-51445-6), Chapter VII, Theorem 7.1.
- Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, ISBN 978-0-9865716-0-2, [publisher](https://deductivepress.ca/), Chapter 15.
