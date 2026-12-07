# Configurations of a labeled tetrahedral center

Number the vertices of a fixed regular
tetrahedron by `Fin 4`. In this finite model its proper rotation group is
`alternatingGroup (Fin 4)`: proper rotations induce exactly the even vertex permutations.
A placement `p : Fin 4 ≃ L` supplies four distinct labels, each used once. Its configuration
is the orbit `configuration L p`; a placement `q` belongs to it exactly when a proper rotation
superimposes the placements with each label matched to itself, `q (r v) = p v` at every vertex.
Vertex numbers remain reference addresses, while the action sends the label at `v` to `r v`:
`(r • p) w = p (r⁻¹ w)`. Reflections and renaming labels are excluded.

## Sources

- J. S. Milne, *Group Theory*, v4.01, chapter 4, “Orbits,” p. 58, https://www.jmilne.org/math/CourseNotes/GT.pdf#page=58; John McMurry, *Organic Chemistry*, 10th ed., §5.1, Figs. 5.2–5.3, https://openstax.org/books/organic-chemistry/pages/5-1-enantiomers-and-the-tetrahedral-carbon; Dana C. Ernst, *An Inquiry-Based Approach to Abstract Algebra*, §4.4, Remark 4.4.1, https://math.libretexts.org/Bookshelves/Abstract_and_Geometric_Algebra/An_Inquiry-Based_Approach_to_Abstract_Algebra_%28Ernst%29/04%3A_Families_of_Groups/4.04%3A_Alternating_Groups.
