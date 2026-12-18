# Ernst-Sumners theorem: rational tangle equations determine the topology of site-specific recombination

In the tangle model of processive site-specific recombination, the substrate and the first two Tn3 resolvase products leave four rational solutions for the bound exterior and recombinant tangles, and the third product leaves exactly one.

Let a synaptic complex be modelled, with the free exterior tangle trivial as in the source, by a bound exterior tangle $O$, a substrate tangle $P$ and a recombinant tangle $R$: the substrate is the numerator closure $N(O+P)$ and the product of $k$ processive rounds is $N(O+R+\dots+R)$ with $k$ copies of $R$. Knots and links are taken up to ambient isotopy with chirality, and $b(\alpha,\beta)$ is the two-bridge knot or link with Schubert invariants $\alpha,\beta$. For Tn3 resolvase the substrate is the unknot $b(1,1)$ and the products of rounds $1,2,3$ are the Hopf link $b(2,1)$, the figure-eight knot $b(5,2)$ and the Whitehead link $b(8,3)$ with the chirality of the source.

**Theorem (Ernst and Sumners, 1990).** Under the hypotheses above, if $O$ and $R$ are rational tangles, the system of the first three equations below has exactly four solutions $(O,R)$, listed in the source, and the full system of four equations has the unique solution:

$$
\begin{cases}N(O+P)=b(1,1)\\ N(O+R)=b(2,1)\\ N(O+R+R)=b(5,2)\\ N(O+R+R+R)=b(8,3)\end{cases}\quad\implies\quad O=(-3,0),\ \ R=(1).
$$

The substrate tangle $P$ appears only in the first equation; it is not assumed rational and is not determined. As a consistency check, the closures $N(O+k)$ with $O$ of fraction $-1/3$ have fractions $2/3,5/3,8/3$ for $k=1,2,3$, matching the observed products; this check is not the enumeration, which uses the classification of rational tangles and two-bridge links.

## Depends on

- [Smooth ambient isotopy of Euclidean 3-space](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/ambient-isotopy.md)
- [Hopf Link](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/hopf-link.md)

## Proof depends on

- [Hopf Link](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/hopf-link.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tangles, sums, numerator closure, rational tangles and Conway's fractions; the processive model with trivial free exterior tangle.
2. Two-bridge knots and links, Schubert's classification and chirality; the Hopf link as b(2,1).
3. Solution of the system of the first three equations: the four rational candidate pairs.
4. Elimination by the Whitehead-link equation and uniqueness of the Tn3 solution.

## Sources

- [C. Ernst and D. W. Sumners, *A calculus for rational tangles: applications to DNA recombination*, Mathematical Proceedings of the Cambridge Philosophical Society 108(3) (1990), 489-515.](https://doi.org/10.1017/S0305004100069383)
