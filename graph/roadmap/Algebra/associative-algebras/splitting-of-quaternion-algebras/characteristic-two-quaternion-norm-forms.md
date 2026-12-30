# The reduced norm detects splitting and isomorphism of quaternion algebras in characteristic two

Let $K$ be a field of characteristic two. Here a quaternion algebra over $K$ is a four-dimensional central simple $K$-algebra $Q$. It is a division algebra when $xy=0$ implies $x=0$ or $y=0$ for $x,y\in Q$, and it is split when it is not a division algebra; a split quaternion algebra is isomorphic to the matrix algebra $M_2(K)$. Write $\mathrm{Nrd}_Q:Q\to K$ for the reduced norm of $Q$; on the four-dimensional $K$-vector space $Q$ it is a quadratic form.

In characteristic two, write $[1,a]$ for the binary form $(x,y)\mapsto x^2+xy+ay^2$ and $b[1,a]$ for $(x,y)\mapsto b(x^2+xy+ay^2)$. A quadratic two-fold Pfister form over $K$ is a form isometric to $[1,a]\perp b[1,a]$ for some $a\in K$ and $b\in K^\times$, the two summands using disjoint pairs of variables. A four-dimensional form is hyperbolic when it is isometric to the orthogonal sum of two planes $(x,y)\mapsto xy$.

Let $Q$ and $Q'$ be quaternion algebras over $K$.

1. $\mathrm{Nrd}_Q$ is a quadratic two-fold Pfister form (§6.1).
2. $Q$ and $Q'$ are isomorphic as $K$-algebras if and only if $\mathrm{Nrd}_Q$ and $\mathrm{Nrd}_{Q'}$ are isometric (Proposition 6.1).
3. $Q$ is split if and only if $\mathrm{Nrd}_Q$ is hyperbolic (Proposition 6.1).
4. If $Q$ is a division algebra, then $\mathrm{Nrd}_Q$ is anisotropic (from Proposition 6.1 and p. 4).

## Depends on

- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md): $K$ has characteristic two.
- [Field](../../rings-and-fields/field.md): $K$ is a field.
- [Simplicity of a ring and its two-sided ideals](../simple-and-semisimple-rings/simple-ring.md): a central simple $K$-algebra is a finite-dimensional associative $K$-algebra with identity that is a simple ring and whose centre is $K$.
- The reduced norm of a central simple algebra; the source refers to Draxl, *Skew Fields*, §22, Definition 2, for its definition.
- [Anisotropy is invariant under isometry](../../../LinearAlgebra/bilinear-and-quadratic-forms/isometries-of-quadratic-forms/anisotropic-iff.md) uses the relevant notions: anisotropy means that only the zero vector has value zero, and an isometry is a linear bijection preserving the quadratic values.
- [Evaluating an orthogonal sum of systems of quadratic forms](../../../LinearAlgebra/bilinear-and-quadratic-forms/systems-of-quadratic-forms/system-orthogonal-sum-apply.md) with a singleton index gives $(q\perp r)(v,w)=q(v)+r(w)$.

## Proof depends on

- The source computes the first clause from an explicit basis of a quaternion algebra (§6.1, p. 12), and its proof of Proposition 6.1 refers to Elman, Karpenko and Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*, (12.5).
- A Pfister form is either anisotropic or hyperbolic (p. 4 of the source, with a reference to the same book, (9.10)).

## Sources

- Adam Chapman, Andrew Dolphin and Ahmed Laghribi, *Total linkage of quaternion algebras and Pfister forms in characteristic two*, J. Pure Appl. Algebra 220 (2016), no. 11, 3676–3691, DOI 10.1016/j.jpaa.2016.05.006. Locators refer to arXiv:1403.6682v3 ([abstract page](https://arxiv.org/abs/1403.6682)): quadratic forms, hyperbolicity and Pfister forms, pp. 3–4; definitions of quaternion, division and split algebras, the reduced norm and its Pfister form, §6.1, p. 12; Proposition 6.1, p. 12.
