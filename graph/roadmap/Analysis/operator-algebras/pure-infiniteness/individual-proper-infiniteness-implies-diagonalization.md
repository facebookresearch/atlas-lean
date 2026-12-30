# Individual proper infiniteness gives full two-corner diagonalization, as a statement

Let $A$ be any possibly nonunital complex C*-algebra with its spectral positive order. Form the norm completion of the union of the finite C*-matrix corners under upper-left block embeddings (zero padding). Suppose that for each $h\ge0$ the $2$-by-$2$ diagonal corner with two copies of $h$ is a norm limit of $r_j^*h r_j$ in this stabilization, with $h$ on the right embedded in the one-by-one corner.

This is the statement that, under this assumption, for all positive $a,b$, every $c\in A$ and every $\epsilon>0$ there are $s,t\in A$ with $\|s^*a s-a\|<\epsilon$, $\|t^*b t-b\|<\epsilon$ and $\|s^*ct\|<\epsilon$. In particular, for every positive $x,y$ the same conclusion holds with $a=x^2,b=y^2,c=xy$, the strong pure infiniteness clause. No exactness hypothesis is used.

Kirchberg and Sierakowski, in their accepted Münster J. Math. manuscript (Remark 3.2(iii)), write that "In general, it is an open question whether the notions of strong pure infiniteness, pure infiniteness and weak pure infiniteness coincide or not", and that "When A is simple, the three properties are equivalent". The statement here has been claimed in an OpenAI preprint, "Weak pure infiniteness and O∞ absorption" (25 September 2026).

## Depends on

- [Strong pure infiniteness via two-corner diagonalization](strong-pure-infiniteness-via-two-corner-diagonalization.md)

## Expansion


- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.
- The linked definition gives the two-corner formulation of strong pure infiniteness with separate tolerances. The remaining pages should cover the stabilization, individual proper infiniteness, and the intermediate results of the cited preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.MainGap.Manuscript.individual_to_strong_main` in the challenge file [lean/ComparatorChallenges/IndividualStrongInfiniteness.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/IndividualStrongInfiniteness.lean#L319-L326), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/IndividualStrongInfiniteness.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- E. Kirchberg and A. Sierakowski, *Filling families and strong pure infiniteness*, Münster J. Math., accepted manuscript, <https://www.uni-muenster.de/FB10/mjm/acc/mjm-Sierakowski.pdf>: Remark 3.2(iii).
- OpenAI, *Weak pure infiniteness and O∞ absorption* (25 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Weak-pure-infiniteness-and-O-infinity-absorption-September-25-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
