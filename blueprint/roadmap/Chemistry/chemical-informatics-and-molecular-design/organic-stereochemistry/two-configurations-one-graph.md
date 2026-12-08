# Two configurations, one bond graph

**Theorem.** For a rigid regular tetrahedron with four distinct labels, the 24 bijective vertex labelings form exactly two [configurations under proper rotations](tetrahedral-configuration.md), each containing 12 labelings. A plane reflection symmetry interchanges the two classes. On forgetting the positions, both classes give the same center-to-label bond graph.

## Work it out

Number the vertices 1 through 4 on a reference drawing. A word lists the labels at those vertices in that order. For example, `ABCD` and `ABDC` have the same first two labels and exchange the last two. The numbers belong to the drawing, not to the bond graph.

A proper rotation of the regular tetrahedron permutes its vertices evenly. In addition to the identity there are two nontrivial turns about each of the four vertex-to-opposite-face axes (eight 3-cycles) and a half-turn about each of the three axes through opposite edge midpoints (three double transpositions). These 12 permutations exhaust the alternating group on four vertices, whose [order is 12](../../../GroupTheory/permutation-groups/symmetric-groups/order-of-alternating-group.md). No other rotation is possible: the image of one vertex has four choices, and the three vertices of the opposite face must keep their cyclic order when viewed from that vertex, leaving three choices.

A rotation fixing a placement must fix the vertex of each label. Only the identity does, so each placement has 12 distinct rotated images. Since $4!=24$, there are two classes. The plane through vertices 1 and 2 and the midpoint of edge 34 reflects the tetrahedron into itself and swaps just vertices 3 and 4. This odd permutation takes `ABCD` to `ABDC` and exchanges the two classes.

**Illustrative input:** labels A, B, C, D, used exactly once. List the permutations alphabetically. For each word count the pairs of positions in which the earlier letter comes later in the alphabet (inversions). Relative to `ABCD`, an even count puts the word in the first row and an odd count in the second. Why does this test work? Sorting by adjacent out-of-order swaps removes exactly one inversion per swap. The final word `ABCD` has none, so inversion parity is transposition parity. For example, `ACDB` has two inversions and `ABDC` has one.

| Representative | Labelings in its rotation orbit |
| --- | --- |
| `ABCD` | `ABCD` `ACDB` `ADBC` `BADC` `BCAD` `BDCA` `CABD` `CBDA` `CDAB` `DACB` `DBAC` `DCBA` |
| `ABDC` | `ABDC` `ACBD` `ADCB` `BACD` `BCDA` `BDAC` `CADB` `CBAD` `CDBA` `DABC` `DBCA` `DCAB` |

To check the rows without drawing 24 pictures, start with each representative and repeatedly apply the turns `(234)` and `(12)(34)` to vertex positions, keeping each new word until no further words appear. These moves preserve parity and produce the 12 entries in each row.

## Forget the positions, not the labels

Call the center `c` and name each leaf by the label it carries. Use the atom-label and bond-order data of a [molecular graph](../molecular-string-representations/molecular-graphs-under-valence-constraints.md): the letters stand for substituents treated as single labeled leaves, not specified elements. No valence budget is assumed or tested. For every word the four single bonds are c–A, c–B, c–C, c–D. If vertices are stored by position instead, the outputs for any two words are label-preservingly isomorphic: match center to center and each leaf to the leaf bearing the same letter. That correspondence need not be a rotation. One graph here does **not** mean that the mirror configurations can be superimposed.

**Change a hypothesis.** Replace B with A. Now a placement assigns A twice and C and D once each, rather than being a bijection onto four labels. Use the same rotation-matching rule. There are 12 distinct words, not 24. Any odd permutation taking one word to another can be made even by first swapping the two equal labels in the starting word. All 12 words therefore lie in one rotation orbit. Alternatively, keep the four distinct labels but allow reflections as well as rotations: the two original rows merge. Neither experiment counts isomers of general molecules, predicts stability, or assigns a configuration from measured data.

## Depends on

- [Configurations of a labeled tetrahedral center](tetrahedral-configuration.md)
- [Molecular graphs under valence constraints](../molecular-string-representations/molecular-graphs-under-valence-constraints.md)

## Proof depends on

- [Configurations of a labeled tetrahedral center](tetrahedral-configuration.md)
- [Molecular graphs under valence constraints](../molecular-string-representations/molecular-graphs-under-valence-constraints.md)
- [Alternating group on a finite set](../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)
- [Order of the alternating group](../../../GroupTheory/permutation-groups/symmetric-groups/order-of-alternating-group.md)

## Sources

- Dana C. Ernst, *An Inquiry-Based Approach to Abstract Algebra*, [§4.4, Theorems 4.4.2–4.4.3 and Remark 4.4.1](https://math.libretexts.org/Bookshelves/Abstract_and_Geometric_Algebra/An_Inquiry-Based_Approach_to_Abstract_Algebra_%28Ernst%29/04%3A_Families_of_Groups/4.04%3A_Alternating_Groups): parity, the order of the alternating group and tetrahedral rotations. The enumeration applies those facts to the displayed input.
- John McMurry, *Organic Chemistry*, 10th ed., [§5.1, Figs. 5.2–5.3](https://openstax.org/books/organic-chemistry/pages/5-1-enantiomers-and-the-tetrahedral-carbon), for the matched-label mirror test and the repeated-group contrast; [§3.2, Fig. 3.3](https://openstax.org/books/organic-chemistry/pages/3-2-alkanes-and-alkane-isomers), for drawings that specify connections but not geometry.
