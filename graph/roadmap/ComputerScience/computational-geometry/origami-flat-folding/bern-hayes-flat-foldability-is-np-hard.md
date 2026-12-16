# Bern–Hayes: flat foldability is NP-hard

Deciding whether a crease pattern folds flat is NP-hard, with or without a prescribed mountain–valley assignment. Bern and Hayes claimed both in 1996; Akitaya et al. found gaps in the original reductions and gave complete proofs, valid even for box-pleated crease patterns.

**Theorem (Bern and Hayes, 1996; Akitaya, Cheung, Demaine, Horiyama, Hull, Ku, Tachi and Uehara, 2016).** The sheet of paper is a simple polygon $P \subset \mathbb{R}^2$, a closed topological disk, so that it has no holes around which local foldings could fail to fit together. A *crease pattern* on $P$ is a finite straight-line graph drawn in $P$, given by the coordinates of its vertices; it is *box-pleated* if all its vertices lie in the integer lattice $\mathbb{Z}^2$ and every crease is parallel to a coordinate axis or to one of the diagonals $y = \pm x$. It is *locally flat-foldable* if at every interior vertex the number $2j$ of incident creases is even and positive and the angles $\theta_1, \dots, \theta_{2j}$ between cyclically consecutive creases satisfy $\theta_1 - \theta_2 + \theta_3 - \dots - \theta_{2j} = 0$ (the Kawasaki–Justin condition). Evenness is part of the condition: rays at $0^\circ, 90^\circ, 270^\circ$ have gaps $90^\circ, 180^\circ, 90^\circ$ with alternating sum $0$ from that start, but the composition of the three reflections across the creases has determinant $-1$ and cannot return the first face to itself. Under this condition the composition of the reflections around each interior vertex is the identity, and since $P$ is simply connected there is an isometric flat folding $f : P \to \mathbb{R}^2$ whose creases (the interior points of $P$ where $f$ is not differentiable) are exactly the drawn edges, unique up to isometries of the plane. A *flat folding* of the crease pattern is such an $f$ together with a *global layer ordering*: an above/below relation, defined for distinct points with the same image at least one of which is not on a crease, that is antisymmetric and transitive and satisfies the consistency (tortilla–tortilla), face–crease non-crossing (taco–tortilla) and crease–crease non-crossing (taco–taco) conditions; it induces a mountain–valley assignment of the creases. Consider the decision problems:

(i) *unassigned flat foldability*: given a locally flat-foldable crease pattern, does it have a flat folding?

(ii) *assigned flat foldability*: given a locally flat-foldable crease pattern and a mountain–valley assignment of its creases, does it have a flat folding that induces the given assignment?

Both problems are NP-hard. Restricted to box-pleated crease patterns, encoded by integer coordinates, both are NP-complete.

Bern and Hayes announced both statements with reductions from not-all-equal 3-SAT. Akitaya et al. showed that one of the two crossover gadgets of the unassigned reduction, for wires meeting at $45^\circ$, does not transmit signals correctly, and found the gadgets of the assigned reduction too convoluted to verify; their new reductions prove both statements, already for box pleating. The theorem as stated therefore rests on their proof. Hardness of the restricted box-pleated problems implies hardness of the general ones, which contain them.

## Expansion

The reductions go through SCN-satisfiability, a form of not-all-equal 3-SAT whose variable–clause incidence is embedded in a grid with edges of four slopes and built from five local elements (a variable, two splits, a crossing and a clause). A meta-theorem reduces NP-hardness of a folding problem to simulating these elements by gadgets in which wires of equal colour must carry equal values, the three wires at a clause cannot all carry the same value, and gadgets can be joined consistently. In the unassigned case a variable is a pleat, a pair of nearby parallel creases, which by pleat consistency has exactly two flat-folded states; the reduction uses only the perpendicular crossover, together with split and clause gadgets, all box-pleated, and wire widths are chosen consistently because the gadgets change widths by factors of $\sqrt2$ in a controlled way.

The assigned case uses analogous box-pleated gadgets in which the prescribed assignment forces the pleat states; every point of the folded state carries at most $25$ layers. Membership in NP for box-pleated inputs uses an implicit polynomial-size representation of the global layer ordering, whose conditions can be checked in polynomial time.

Key unstated prerequisites needed before this node is ready for formalization:

- Isometric flat foldings, the Kawasaki–Justin condition, and global layer orderings with the taco–taco and taco–tortilla conditions
- Mountain–valley assignments induced by layer orderings, and pleat and path consistency
- Not-all-equal 3-SAT and its planar grid-embedded variant used as the source problem

## Depends on

- [Flat foldings of crease patterns](flat-foldings-of-crease-patterns.md)

## Proof depends on

- [Flat foldings of crease patterns](flat-foldings-of-crease-patterns.md)

## Sources

- H. A. Akitaya, K. C. Cheung, E. D. Demaine, T. Horiyama, T. C. Hull, J. S. Ku, T. Tachi and R. Uehara, "Box pleating is hard", *Discrete and Computational Geometry and Graphs* (JCDCGG 2015), Lecture Notes in Computer Science 9943, Springer, 2016, 167–179, [https://doi.org/10.1007/978-3-319-48532-4_15](https://doi.org/10.1007/978-3-319-48532-4_15) (Theorems 2 and 3; Section 2 for the definitions; Section 3 for the gaps in the 1996 reductions).
- M. Bern and B. Hayes, "The complexity of flat origami", *Proceedings of the 7th Annual ACM-SIAM Symposium on Discrete Algorithms* (SODA 1996), 175–183 (the original claims of both statements).
