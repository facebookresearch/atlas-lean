# Turaev–Viro–Barrett–Westbury state sum

For a spherical fusion category $\mathcal{C}$ over $\mathbb{C}$ with nonzero global dimension $\dim(\mathcal{C}) \ne 0$, the Turaev–Viro–Barrett–Westbury state sum assigns a scalar to a closed oriented triangulated $3$-manifold by contracting tetrahedral $6j$-symbols over all simple-object edge labellings.

Let $\mathcal{C}$ be a [spherical fusion category](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md) over $\mathbb{C}$ with simple objects $\mathrm{Irr}(\mathcal{C})$, [quantum dimensions](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md) $d_a \ne 0$, global dimension $\dim(\mathcal{C}) = \sum_a d_a^2 \ne 0$, and skeletal [$F$-symbols](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md). Let $(M, \mathcal{T})$ be a closed oriented combinatorial $3$-manifold with branching structure (an acyclic edge orientation).

An **admissible state** is a map $\ell : E(\mathcal{T}) \to \mathrm{Irr}(\mathcal{C})$ assigning a simple object to each edge. Each oriented $2$-simplex $f = (v_0 < v_1 < v_2)$ carries the finite-dimensional multiplicity space $H(f; \ell) = \operatorname{Hom}_{\mathcal{C}}(X_{\ell(v_0 v_2)}, X_{\ell(v_0 v_1)} \otimes X_{\ell(v_1 v_2)})$ and its dual space $H^*(f; \ell) \cong \operatorname{Hom}_{\mathcal{C}}(X_{\ell(v_0 v_1)} \otimes X_{\ell(v_1 v_2)}, X_{\ell(v_0 v_2)})$ paired via the spherical trace. Each $3$-simplex $\Delta \in T_3(\mathcal{T})$ defines a canonical normalized tetrahedral $6j$-tensor $|T_\Delta^{\varepsilon(\Delta)}(\ell)| \in \bigotimes_{f \subset \partial \Delta} H^{\pm}(f; \ell)$ built from the associator (skeletal $F$-symbols) and spherical duality, where $\varepsilon(\Delta) \in \{+1, -1\}$ is the relative orientation of $\Delta$.

The **Turaev–Viro–Barrett–Westbury state sum** is

$$
Z_{\mathrm{TV}}^{\mathcal{C}}(M, \mathcal{T}) = \dim(\mathcal{C})^{-|V(\mathcal{T})|} \sum_{\ell : E(\mathcal{T}) \to \mathrm{Irr}(\mathcal{C})} \left(\prod_{e \in E(\mathcal{T})} d_{\ell(e)}\right) \operatorname{contr}_{\mathcal{T}}\!\left(\bigotimes_{\Delta \in T_3(\mathcal{T})} |T_\Delta^{\varepsilon(\Delta)}(\ell)|\right),
$$

where $\operatorname{contr}_{\mathcal{T}}$ contracts the dual pair of multiplicity spaces across every interior $2$-simplex of $\mathcal{T}$ (and $\dim(\mathcal{C}) \ne 0$ ensures the vertex factor is well-defined). When $\mathcal{C} = \mathrm{Vec}_G^\omega$, every $d_g = 1$, $\dim(\mathcal{C}) = |G|$, and $Z_{\mathrm{TV}}^{\mathrm{Vec}_G^\omega}(M, \mathcal{T})$ recovers the [Dijkgraaf–Witten state sum](dijkgraaf-witten-state-sum-tqft.md) $Z_{\mathrm{DW}}^{G,\omega}(M, \mathcal{T})$.

## Depends on

- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Pivotal and spherical fusion categories](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Three-dimensional Dijkgraaf–Witten state-sum model](dijkgraaf-witten-state-sum-tqft.md)

## Proof depends on

- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Pivotal and spherical fusion categories](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Three-dimensional Dijkgraaf–Witten state-sum model](dijkgraaf-witten-state-sum-tqft.md)

## Informally uses

- [Evaluation of the theta spin network](../../relativity-and-mathematical-physics/spin-networks-and-loop-variables/theta-network-evaluation.md)

## Sources

- [V. G. Turaev, O. Ya. Viro, *State sum invariants of 3-manifolds and quantum 6j-symbols*, Topology 31 (1992), 865–902, Section 1](https://doi.org/10.1016/0040-9383(92)90015-a)
- [J. W. Barrett, B. W. Westbury, *Invariants of piecewise-linear 3-manifolds*, Trans. Amer. Math. Soc. 348 (1996), 3997–4022, Section 2](https://doi.org/10.1090/s0002-9947-96-01660-1)
- [V. Turaev, A. Virelizier, *Monoidal Categories and Topological Field Theory*, Progress in Mathematics 322, Birkhäuser (2017), Chapter 13](https://doi.org/10.1007/978-3-319-49834-8)
