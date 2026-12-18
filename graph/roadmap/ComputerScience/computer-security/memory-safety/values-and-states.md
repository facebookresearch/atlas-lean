# Values and states of the memory-safe language

Fix a set $X$ of local variable names and a countably infinite set $I$ of block
identifiers. A pointer $(i,n)$ names an offset $n\in\mathbb Z$ relative to the
block with identifier $i\in I$. The set of values is the disjoint union

$$
V=\mathbb Z\sqcup\{\mathrm{false},\mathrm{true}\}
  \sqcup\{\mathrm{nil}\}\sqcup(I\times\mathbb Z).
$$

In particular, the invalid pointer $\mathrm{nil}$ is neither the integer $0$
nor a pair. Write $A\rightharpoonup_{\mathrm{fin}} B$ for the partial maps from
$A$ to $B$ whose domains are finite. A state $s=(l,m)$ belongs to

$$
S=(X\rightharpoonup_{\mathrm{fin}} V)
  \times ((I\times\mathbb Z)\rightharpoonup_{\mathrm{fin}} V).
$$

The local store $l$ gives the values of defined variables. The heap $m$ gives
the contents of individual cells. Either domain may be empty. The definition
imposes no interval condition on the offsets present for a given identifier,
and a pointer held in either map need not address a cell in the heap.

The outcome set is $S\sqcup\{\mathrm{error}\}$. Nontermination is not a
further outcome: it means that the partial map from initial states to outcomes
is undefined, written $\bot$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Azevedo de Amorim, C. Hriţcu and B. C. Pierce, [*The Meaning of Memory Safety*](https://doi.org/10.1007/978-3-319-89722-6_4), POST 2018, §2, pp. 82–83, Fig. 1 (pointers, states, outcomes and dangling pointers), and Appendix, Fig. 3, p. 100 (finite domains). See also [arXiv:1705.07354v3](https://arxiv.org/abs/1705.07354v3), §2, Fig. 1, p. 4, and Appendix, Fig. 3, p. 20.
