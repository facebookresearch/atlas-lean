# From a Post correspondence solution to a jigsaw rectangle

Let $(t_i,b_i)$ be a finite list of pairs of nonempty words over a fixed finite alphabet. Construct the jigsaw pieces for this list as in the proof of Lemma 4 of Banbara, Minato, Ono and Uehara. If there are indices $i_1,\ldots,i_k$, with $k\ge 1$ and repetitions allowed, such that

$$
t_{i_1}\cdots t_{i_k}=b_{i_1}\cdots b_{i_k},
$$

then copies of the constructed pieces tile a finite rectangle with color $0$ on its boundary and complementary nonzero colors across its interior edges.

## Depends on

- [The Post correspondence problem](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Color-matched square jigsaw tilings](color-matched-square-jigsaws.md)

## Proof sketch

Lay out the upper words in order along the top row and the lower words in the same index order along the bottom row. Each word is a strip whose internal joins have their own colors. Its first square marks the index of the pair. The two rows have the same length, but corresponding words need not start in the same column.

Leave enough room between the rows to join corresponding indices by disjoint paths. A path goes straight down when the starts agree; otherwise it goes down, across and down again. At a bend the pieces expose the first letter of the corresponding word. Letter-carrying pieces fill the remaining cells by matching letters within columns, and the side pieces complete the zero-colored boundary. Figure 5 shows the construction for the index sequence $2,1,3,2,4$.

## Sources

- M. Banbara, S. Minato, H. Ono and R. Uehara, “On the Computational Complexity of Generalized Common Shape Puzzles”, [SOFSEM 2024](https://doi.org/10.1007/978-3-031-52113-3_4), pp. 55–68. [arXiv:2305.10749v1](https://arxiv.org/abs/2305.10749v1), §4.1, proof of Lemma 4: word strips and connectors in Figure 4 and pp. 7–8; forward implication from “We first assume that the sequence” on p. 8 through the first paragraph of p. 10, including Figure 5 on p. 9.
