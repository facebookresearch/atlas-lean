# Folding gadgets simulate Boolean circuits in the square binary tiling

Boolean circuits can be embedded, by flat-folding gadgets, into every rectangle of the [square binary tiling](square-binary-tiling.md), with signals passed between neighboring rectangles and between each rectangle and its children.

**Statement (Eppstein, Observations 18, 20 and 21).** Use the variable, split, clause and cross gadgets that Akitaya et al. built for the NP-hardness of flat folding, in their labeled or in their unlabeled form, and lay them out schematically on a grid of $2k \times k$ squares in a $2 \times 1$ rectangle, with variable gadgets crossing the midpoints of the sides of the grid squares. A variable gadget is a pleat whose two foldings carry a Boolean value, and halt gates prevent the pattern from folding when their input signal is true.

1. Any combinational (acyclic) Boolean circuit, with halt gates allowed, can be simulated in this layout, with its inputs and outputs at arbitrarily chosen grid-square midpoints on the boundary of the rectangle, for every sufficiently large $k$.
2. The variable gadgets of such a layout can be given compatible widths at every cross, split and clause gadget.
3. A fixed layout of split and clause gadgets at the boundary between a rectangle and its children, whose gadgets have half the width, preserves the signal values across that boundary, has compatible widths at all of its gadgets, and is aligned with the grid squares of both rectangles.

## Expansion

This node bundles Observations 18, 20 and 21 and the realignment of Section 6.6, to be split into pages. Together with the realignment of the unlabeled clause gadgets, the three observations let one place a scaled copy of a single finite crease pattern in every rectangle of the square binary tiling so that the foldings of the whole pattern simulate the circuit in every rectangle, with signals passed between left and right neighbors and from each rectangle to its children. A good expansion adds a page for each pending prerequisite below and links it under the dependency sections.

- Statement prerequisite: the pleat (variable), split, clause and cross gadgets of Akitaya et al., "Box pleating is hard", in their labeled and unlabeled forms, with the Boolean values their foldings allow, as used in Section 6.4 of Eppstein's paper. These come from a separate source, which a page must read.
- Proof prerequisite: the width relation of Lemma 19 of Eppstein's paper. Width is the amount by which folding a variable gadget reduces the distance between points on opposite sides of it. Where three variable gadgets meet, two at right angles to each other and the third at $135^\circ$ to both, and the two right-angled gadgets have equal widths, those widths are $1/\sqrt{2}$ times the width of the third.
- Proof prerequisite: Observation 20 (compatible widths: width $w$ for the horizontal and vertical gadgets and $w/\sqrt{2}$ for the diagonal ones) and Observation 21 (the scale transition of Fig. 22).
- Proof prerequisite: the realignment of Section 6.6, which keeps the misaligned symmetry axes of the unlabeled clause gadget (Fig. 23) from propagating across scales (Figs. 24 and 25).

## Depends on

- [The square binary tiling](square-binary-tiling.md)
- [Flat foldings of crease patterns](flat-foldings-of-crease-patterns.md)

## Proof depends on

None.

## Sources

- David Eppstein, "Computational Complexities of Folding", *Journal of Information Processing* 33 (2025), 954–973, doi:10.2197/ipsjjip.33.954: Section 6.4 ("Circuits in Binary Tiles", with Observation 18 and Fig. 19), Section 6.5 ("Scale", with Lemma 19, Observations 20 and 21 and Figs. 20–22) and Section 6.6 ("Alignment", Figs. 23–25).
- H. A. Akitaya, K. C. Cheung, E. D. Demaine, T. Horiyama, T. Hull, J. S. Ku, T. Tachi and R. Uehara, "Box pleating is hard", *Discrete and Computational Geometry and Graphs (JCDCGG 2015)*, Lecture Notes in Computer Science 9943, Springer (2016), 167–179, doi:10.1007/978-3-319-48532-4_15: the gadgets, cited for attribution as described in Section 6.4 of Eppstein's paper.
