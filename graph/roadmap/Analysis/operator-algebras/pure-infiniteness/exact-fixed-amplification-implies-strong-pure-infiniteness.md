# A fixed proper-infinite amplification implies strong pure infiniteness under exactness, as a statement

In an exact possibly nonunital complex C*-algebra $A$ with the star order, suppose there is one integer $n\ge1$ for which the $n$-copy diagonal of every nonzero positive element is properly infinite in the rectangular matrix comparison sense. This is the statement that, under this assumption, for all positive $a,b$ and every $\epsilon>0$ there are $s,t\in A$ satisfying

$$\|s^*a^2s-a^2\|<\epsilon,\qquad \|t^*b^2t-b^2\|<\epsilon,\qquad \|s^*ab t\|<\epsilon.$$

Kirchberg and Sierakowski, in their accepted Münster J. Math. manuscript (Remark 3.2(iii)), write that "In general, it is an open question whether the notions of strong pure infiniteness, pure infiniteness and weak pure infiniteness coincide or not", and that "When A is simple, the three properties are equivalent". The statement here, for exact algebras, has been claimed in an OpenAI preprint, "Weak pure infiniteness and O∞ absorption" (25 September 2026).

## Depends on

- [A fixed proper-infinite amplification descends in exact C*-algebras, as a statement](exact-fixed-amplification-implies-individual-proper-infiniteness.md).
- [Strong pure infiniteness in two-corner form](strong-pure-infiniteness-via-two-corner-diagonalization.md).

## Proof depends on

- [A fixed proper-infinite amplification descends in exact C*-algebras, as a statement](exact-fixed-amplification-implies-individual-proper-infiniteness.md).
- [Individual proper infiniteness gives full two-corner diagonalization, as a statement](individual-proper-infiniteness-implies-diagonalization.md)

## Expansion

The linked definition gives the two-corner formulation of strong pure infiniteness. The remaining expansion should supply or link definitions of exactness, rectangular matrix comparison, proper infiniteness, and the fixed-amplification hypothesis, and document the intermediate steps for the two linked implications with exact locators in the challenge file and preprint.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.WeakPureInfiniteness.exact_weaklyPurelyInfinite_stronglyPurelyInfinite` in the challenge file [lean/ComparatorChallenges/ExactInfiniteness.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactInfiniteness.lean#L170-L173), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactInfiniteness.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- E. Kirchberg and A. Sierakowski, *Filling families and strong pure infiniteness*, Münster J. Math., accepted manuscript, <https://www.uni-muenster.de/FB10/mjm/acc/mjm-Sierakowski.pdf>: Remark 3.2(iii).
- OpenAI, *Weak pure infiniteness and O∞ absorption* (25 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Weak-pure-infiniteness-and-O-infinity-absorption-September-25-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
