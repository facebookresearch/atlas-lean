# The affine-line Milnor–Witt residue sequence

For every field $F$ and integer $n$ there is a short exact sequence

$$
0\to K_n^{MW}(F)\to K_n^{MW}(F(T))\to\bigoplus_{P\ \text{monic irreducible}}K_{n-1}^{MW}(F[T]/P)\to0.
$$

Here $P$ is normalized as the uniformizer at its closed point.

## Proof sketch

The constant-field inclusion has the retraction $\alpha\mapsto\partial_T([T]\alpha)$. The degree filtration and its graded residue isomorphisms show that a residue-free class lies in $L_0$. For a specified finite residue family, lift its largest-degree components and then recursively cancel the smaller-degree residues. The decreasing degrees terminate and give surjectivity. The action of constant unit symbols retains the $\epsilon$ sign of the degree-one unit-action formula.

## Depends on

- [The uniformizer residue map](../residue-maps/milnor-witt-uniformizer-residue.md)

## Proof depends on

- [The graded polynomial residue isomorphism](milnor-witt-polynomial-graded-residue.md)
- [Finite support of Milnor–Witt residues](../residue-maps/milnor-witt-residue-finite-support.md)

## Sources

- Morel, *A¹-Algebraic Topology over a Field*, Lecture Notes in Mathematics 2052 (2012) — [published book](https://doi.org/10.1007/978-3-642-29514-0), Theorem 3.24.
- Morel, *A¹-Algebraic Topology over a Field* — [author copy](https://www.math.lmu.de/~morel/Prepublications/A1TopologyLNM.pdf#page=73), Theorem 2.24, pp. 72–76 (degree filtration).
