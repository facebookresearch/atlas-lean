# A fixed power bound for square-difference-free sets

There are real constants $c>0$ and $C$ such that for every integer $N\ge1$ and every $A\subseteq\{1,\ldots,N\}$,

$$
\bigl(\forall a,b\in A\;\forall m\in\mathbb N_{\ge1},\ a-b\ne m^2\bigr)\quad\Longrightarrow\quad |A|\le C N^{1-c}.
$$

Subtraction is in the integers, both orders of a pair are tested, and zero is allowed as a difference. The constants do not depend on $N$ or $A$.

**Proof.** For $G=L_{[N],\mathcal P_N,Q}\mathbf1_A$, the constant Fourier coefficient is $|A|/N$. The signed seminorm dominates the absolute value of the uniform mean, so $(|A|/N)^d\le Y(N,A)$. In the zero-based interval used for the induction step, apply the same bounds to $A-1\subseteq\{0,\ldots,N-1\}$: translation preserves cardinality and all integer differences. Combining the density lower bound with power decay gives $c=a_0/d$ and $C=C_0^{1/d}$. This is where density enters the argument. The bound is quantitative: it implies the [Furstenberg–Sárközy theorem](furstenberg-s-rk-zy-theorem/furstenberg-sarkozy.md) by translating a section of length $N$ to $[N]$ and letting $C N^{-c}$ tend to zero, not conversely.

**Source status (November 24, 2026).** The outline follows the argument of a 2026 unrefereed preprint dated September 24. The November 24 public Lean snapshot proves the displayed statement as `OAI.SquareDifference.power_saving`; its Comparator target uses precisely this integer-difference condition and all $N\ge1$.

Bloom and Maynard's refereed Theorem 1 gives a different bound: for sufficiently large $N$, $|A|\ll N/(\log N)^{c_1\log\log\log N}$ with $c_1>0$ absolute. Their introduction posed the fixed-power alternative as an open problem at the time; their theorem is not a proof of the fixed power saving.

## Depends on

- Finite integer intervals, cardinality, and real powers of a positive integer.

## Proof depends on

- [The signed square-difference functional](signed-square-difference-functional.md)
- [Power decay of the maximal signed functional](power-decay-of-square-difference-functional.md)
- The density lower bound from the constant coefficient and the mean inequality (Lemma 4.2).

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=47), September 24, 2026, Theorem 1.1 (p. 2), Lemma 4.2 (p. 20), and proof of Theorem 1.1 (p. 47).
- [Set functional and density lower bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/Endpoint.lean#L64-L76), in the accompanying public formalization.
- [Extraction of the density exponent](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/Main.lean#L21-L52), in the accompanying public formalization.
- [Proof of the integer-interval theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/Main.lean#L83-L91), in the accompanying public formalization.
- [SquareDifference Comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SquareDifference.lean#L7-L14), [Comparator configuration and permitted axioms](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SquareDifference.json), and [scope of the formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/182.md).
- Thomas F. Bloom and James Maynard, “A new upper bound for sets with no square differences,” *Compositio Mathematica* **158** (8) (2022), 1777–1798, [journal article](https://doi.org/10.1112/S0010437X22007679); [arXiv:2011.13266v2](https://arxiv.org/abs/2011.13266v2), Theorem 1 and Introduction, “Other results and generalizations.”
