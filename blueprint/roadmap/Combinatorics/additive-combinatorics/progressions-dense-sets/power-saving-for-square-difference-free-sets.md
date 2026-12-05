# Is there a power saving for square-difference-free sets?

This is the statement that there are real constants $c\gt 0$ and $C$ such that for every integer $N\ge1$ and every $A\subseteq\{1,\ldots,N\}$,

$$
\bigl(\forall a,b\in A\;\forall m\in\mathbb N_{\ge1},\; a-b\ne m^2\bigr)\quad\Longrightarrow\quad |A|\le C N^{1-c}.
$$

Here subtraction is in the integers, both orders of a pair are tested, and zero is not a forbidden difference. The constants are independent of $N$ and $A$.

Bloom and Maynard show that if $\mathcal{A}\subset\{1,\ldots,N\}$ has no solutions to $a-b=n^2$ with $a,b\in\mathcal{A}$ and $n\geq1$ then "$\lvert \mathcal{A}\rvert \ll \frac{N}{(\log N)^{c\log\log \log N}}$ for some absolute constant $c\gt 0$" (abstract, Theorem 1), and write that "whether the true order of magnitude of $r(N)$ is $N^{1-o(1)}$ or $N^{1-c}$ for some absolute constant $c \gt 0$ remains a fascinating open problem", where $r(N)$ is "the size … of the largest set $\mathcal{A} \subset \{1, \dots, N\}$ with no non-zero square differences" (Introduction, "Other results and generalizations"). A 2026 preprint claims a proof of the statement: OpenAI, "A power saving for square-difference-free sets", writes "We prove that there are absolute constants c > 0 and C < ∞ such that every set A ⊆ {1, . . ., N} with no nonzero square difference satisfies $|A| \le CN^{1-c}$." (abstract).

## Depends on

- Finite integer intervals, cardinality of their subsets, and real powers with a positive integer base.

## Expansion

This outline follows the argument of a 2026 preprint, which is unrefereed.

Separate the signed square-kernel estimate on finite ordered intervals and the step-fiber transfer on each shorter square-progression interval, then the good-residue contraction with exceptional-prime and ceiling terms. These are usable for the signed functional without the final density lower bound. Sum the recurrence and use the density estimate only in proving the leaf's power saving.

## Proof outline

This outline follows the argument of a 2026 preprint, which is unrefereed.

First state the ordered square-kernel estimate and the transfer of the signed functional along each square-step fiber. Next quantify the good-residue proportion and contraction, and bound the exceptional terms with the ceiling error in the shorter lengths. Finally prove power decay of the maximal functional and use its density lower bound to recover the cardinality estimate, including the finite initial range of $N$.

## Related results

This finite power bound implies the [Furstenberg–Sárközy theorem](furstenberg-s-rk-zy-theorem/furstenberg-sarkozy.md): translate a square-difference-free section of an infinite set from $[0,N)$ to $[1,N]$; its density is then at most $C N^{-c}$, which tends to zero. The qualitative theorem does not give the power bound.

## Sources

- T. F. Bloom and J. Maynard, "A new upper bound for sets with no square differences", *Compositio Mathematica* 158(8) (2022), 1777–1798, <https://doi.org/10.1112/S0010437X22007679>, abstract; Introduction and Theorem 1 as in arXiv:2011.13266.
- OpenAI, "A power saving for square-difference-free sets", preprint, September 2026, abstract, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf>.
