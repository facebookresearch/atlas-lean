# A fixed power bound for square-difference-free sets

This is the statement that there are real constants $c>0$ and $C$ such that for every integer $N\ge1$ and every $A\subseteq\{1,\ldots,N\}$,

$$
\bigl(\forall a,b\in A\;\forall m\in\mathbb N_{\ge1},\ a-b\ne m^2\bigr)\quad\Longrightarrow\quad |A|\le C N^{1-c}.
$$

Subtraction is in the integers, both orders of a pair are tested, and zero is allowed as a difference. The constants do not depend on $N$ or $A$.

**Source status (December 9, 2026).** Bloom and Maynard write that "whether the true order of magnitude of $r(N)$ is $N^{1-o(1)}$ or $N^{1-c}$ for some absolute constant $c \gt 0$ remains a fascinating open problem", where $r(N)$ is the size of the largest set $\mathcal{A} \subset \{1, \dots, N\}$ with no nonzero square differences (accepted manuscript, Oxford ORA, Introduction, "Other results and generalizations", p. 2; published as *Compositio Math.* 158 (2022), 1777–1798). A proof has been claimed in an OpenAI preprint ("A power saving for square-difference-free sets", September 24, 2026), which is unrefereed.

Bloom and Maynard prove that if $\mathcal{A}\subset\{1,\ldots,N\}$ has no solutions to $a-b=n^2$ with $a,b\in\mathcal{A}$ and $n\geq1$, then "$\lvert \mathcal{A}\rvert \ll \frac{N}{(\log N)^{c\log\log \log N}}$ for some absolute constant $c\gt 0$" (abstract, Theorem 1).

## Depends on

- Finite integer intervals, cardinality, and real powers of a positive integer.

## Proof depends on

- [The signed square-difference functional](signed-square-difference-functional.md)
- [Power decay of the signed square-difference functional](power-decay-of-square-difference-functional.md)
- The density lower bound from the constant coefficient and the mean inequality (Lemma 4.2).

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=47), September 24, 2026, Theorem 1.1 (p. 2), Lemma 4.2 (p. 20), and proof of Theorem 1.1 (p. 47).
- [Set functional and density lower bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/Endpoint.lean#L64-L76), in the accompanying public formalization.
- [Extraction of the density exponent](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/Main.lean#L21-L52), in the accompanying public formalization.
- [Integer-interval theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/Main.lean#L83-L91), in the accompanying public formalization.
- [Claimed statement: SquareDifference challenge](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SquareDifference.lean#L7-L14), [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SquareDifference.json), and [scope of the formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/182.md).
- Thomas F. Bloom and James Maynard, “A new upper bound for sets with no square differences,” *Compositio Mathematica* **158** (8) (2022), 1777–1798, [journal article](https://doi.org/10.1112/S0010437X22007679); [arXiv:2011.13266v2](https://arxiv.org/abs/2011.13266v2), Theorem 1 and Introduction, “Other results and generalizations”; [accepted manuscript](https://ora.ox.ac.uk/objects/uuid:59b5fda6-93f9-4ed7-a378-53a9dfea57b2/files/stx31qj685) (Oxford ORA), Introduction, “Other results and generalizations,” p. 2.
