# Positive proportion of good cycle residues

Use the distinguished 24-cycle $v_0,\ldots,v_{23},v_{24}=v_0$ in $V$ as defined in the claimed preprint: at $v_j$ all 161 blocks are the $j$th power of the same 24-cycle in $S_{24}$. Put $M_0=8\prod_{3\le p<P,\ p\text{ prime}}p$. Choose $s_v\in\mathbb Z/M_0\mathbb Z$ independently and uniformly for each $v\in V$. Call the assignment **good** when each directed increment $s_{v_{j+1}}-s_{v_j}$ is $1\pmod8$ and is a nonzero square modulo every odd prime dividing $M_0$. The probability $\rho$ of a good assignment is positive and depends only on the fixed modulus and cycle, not on $N$ or $A$.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)

## Proof depends on

- Chinese remaindering and the existence of local closed chains of strict-square increments.

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=40), September 24, 2026, (8.1) (p. 39) and Lemma 8.1 (p. 40).
- [Existence of the 24-cycle assignment and positive event probability](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/PositiveResidue.lean#L139-L156), in the accompanying public formalization.
- [The good event and its positive probability](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/SmallGood.lean#L69-L94), in the accompanying public formalization.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
