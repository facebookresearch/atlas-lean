# Extending a boundary quadrangulation to hexahedra

**Question as posed (TOPP 27).** Let $P$ be a simply connected polyhedron whose boundary is divided into an even number of quadrilaterals. Can the interior of $P$ always be divided into hexahedra with planar faces that meet face to face and match the given boundary quadrilaterals?

**Partial results.**

For a topological ball whose boundary has $n$ quadrilaterals, Mitchell proved that even $n$ is necessary and sufficient for a topological hex mesh. The cells need only be topological cubes. Eppstein gives a linear-size construction. Carbonera and Shepherd give an explicit construction; Verhetsel, Pellerin and Remacle (§2.1) distinguish its initial $76n$ cells, which can share multiple faces, from a combinatorially valid refinement.

Straight edges and planar faces are different geometric requirements. Trilinear elements have straight edges but bilinear faces (Pietroni et al., “The Trilinear Element”). Verhetsel, Pellerin and Remacle exhibit linear-hexahedron realizations for the two buffer-cell templates in their construction (Fig. 10); their general bound for a ball in Theorem 5.1 is for a *combinatorial* mesh, not a planar-faced realization of every input.

## Depends on

- [Homeomorphism](../../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Keep topological cubes, hexahedra with straight edges and hexahedra with planar faces apart, and require the boundary mesh itself to be preserved.

## Sources

- [The Open Problems Project, problem 27](https://topp.openproblem.net/p27).
- [A characterization of the quadrilateral meshes of a surface which admit a compatible hexahedral mesh of the enclosed volume](https://doi.org/10.1007/3-540-60922-9_38).
- [Linear complexity hexahedral mesh generation](https://doi.org/10.1016/S0925-7721%2898%2900032-7).
- [A constructive approach to constrained hexahedral mesh generation](https://doi.org/10.1007/s00366-009-0168-8).
- Verhetsel, Pellerin and Remacle, [Finding hexahedrizations for small quadrangulations of the sphere](https://doi.org/10.1145/3306346.3323017), §2.1, Fig. 10 and Theorem 5.1.
- Pietroni et al., [Hex-Mesh Generation and Processing: A Survey](https://doi.org/10.1145/3554920), §3, “The Trilinear Element.”
