# Planar-faced hexahedral mesh extending an even boundary quadrangulation

**Question (TOPP 27).** Let $P$ be a simply connected polyhedron in $\mathbb{R}^3$ whose boundary is meshed by an even number of
quadrilaterals. Does $P$ always have a [planar-faced hexahedral mesh](straight-edged-and-planar-faced-hexahedral-meshes.md)
extending the given boundary mesh, that is, a partition of $P$ into hexahedra with planar faces that meet face to face and
whose boundary faces are exactly the given quadrilaterals, with the boundary mesh not subdivided?

**Partial results.**

For a topological ball whose boundary has $n$ quadrilaterals, Mitchell proved that even $n$ is necessary and sufficient for a topological hex mesh. The cells need only be topological cubes. Eppstein gives a linear-size construction. Carbonera and Shepherd give an explicit construction; Verhetsel, Pellerin and Remacle (§2.1) distinguish its initial $76n$ cells, which can share multiple faces, from a combinatorially valid refinement.

Straight edges and planar faces are different geometric requirements. Trilinear elements have straight edges but bilinear faces (Pietroni et al., “The Trilinear Element”). Verhetsel, Pellerin and Remacle exhibit linear-hexahedron realizations for the two buffer-cell templates in their construction (Fig. 10); their general bound for a ball in Theorem 5.1 is for a *combinatorial* mesh, not a planar-faced realization of every input.

## Depends on

- [Straight-edged and planar-faced hexahedral meshes](straight-edged-and-planar-faced-hexahedral-meshes.md)
- [Topological hexahedral mesh extending a boundary quadrilateral mesh](topological-hexahedral-mesh-extending-a-boundary-quadrilateral-mesh.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed reads: "Can the interior of every simply connected
polyhedron whose surface is meshed by an even number of quadrilaterals be partitioned into a hexahedral mesh compatible
with the surface meshing?" (Statement). Its status is "Partially closed, Fall 2006", and it records that "The question of
whether a hexahedral mesh with planar faces exists remains open" (Partial and Related Results).

## Sources

- [The Open Problems Project, problem 27](https://topp.openproblem.net/p27), source file `Problems/P.000027` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures and Partial and Related Results.
- [A characterization of the quadrilateral meshes of a surface which admit a compatible hexahedral mesh of the enclosed volume](https://doi.org/10.1007/3-540-60922-9_38).
- [Linear complexity hexahedral mesh generation](https://doi.org/10.1016/S0925-7721%2898%2900032-7).
- [A constructive approach to constrained hexahedral mesh generation](https://doi.org/10.1007/s00366-009-0168-8).
- Verhetsel, Pellerin and Remacle, [Finding hexahedrizations for small quadrangulations of the sphere](https://doi.org/10.1145/3306346.3323017), §2.1, Fig. 10 and Theorem 5.1.
- Pietroni et al., [Hex-Mesh Generation and Processing: A Survey](https://doi.org/10.1145/3554920), §3, “The Trilinear Element.”
