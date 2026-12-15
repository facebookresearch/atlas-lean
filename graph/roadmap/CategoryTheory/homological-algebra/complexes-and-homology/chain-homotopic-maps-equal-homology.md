# Chain-homotopic chain maps induce the same homomorphism on homology

Let $C$ and $D$ be chain complexes and $f, g\colon C \to D$ chain maps. A chain homotopy between $f$ and $g$ is a family of homomorphisms $P\colon C_n \to D_{n+1}$ satisfying $\partial P + P\partial = g - f$. Then the induced homomorphisms on homology agree: $f_* = g_*\colon H_n(C) \to H_n(D)$ for every $n$.

## Expansion

- Define chain complexes of abelian groups, with boundary maps $\partial\colon C_n \to C_{n-1}$ satisfying $\partial\partial = 0$ (Hatcher, §2.1, p. 106).
- Define chain maps between chain complexes, as families of homomorphisms $f\colon C_n \to D_n$ with $f\partial = \partial f$ (Hatcher, §2.1, p. 111).
- Define the homology groups $H_n(C) = \operatorname{Ker}\partial_n/\operatorname{Im}\partial_{n+1}$ of a chain complex and the homomorphisms $f_*$ induced by a chain map (Hatcher, §2.1, pp. 106 and 111).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Section 2.1, pp. 111-113 (Proposition 2.12 and its proof).
