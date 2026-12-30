# One pair witnesses nonadditivity of every normalized two-quasitrace, as a statement

This is the statement that there exists a separable unital complex $C^*$-algebra $A$ admitting a normalized two-quasitrace and two positive contractions $a,b$ such that every normalized two-quasitrace $\tau$ on $A$ satisfies $\operatorname{Re}(\tau(a+b)-\tau(a)-\tau(b))\geq1/144$. The contractions are chosen before $\tau$, and positivity means $x^*x$ for some $x$. Here a one-quasitrace $\tau:A\to\mathbb C$ has real nonnegative values on $x^*x$, equal values on $x^*x$ and $xx^*$, obeys $\tau(h+ik)=\tau(h)+i\tau(k)$ for self-adjoint $h,k$, and is complex linear on each closed commutative (possibly nonunital) star subalgebra. A two-quasitrace extends as a one-quasitrace on $M_2(A)$ along the upper-left corner; normalization is $\tau(1)=1$.

Haagerup (2014) proved that "all 2-quasitraces on a unital exact C*-algebra are traces", with the consequence that "Every stably finite exact unital C*-algebra has a tracial state", and called this "a partial solution to a well known problem of Kaplansky". An algebra with normalized 2-quasitraces but no tracial state, refuting the general quasitrace conjecture, has been claimed in an OpenAI preprint, "A counterexample to Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness" (23 September 2026).

## Expansion

Separate nonemptiness of the quasitrace class from the universal defect estimate. Verify the numerical $1/144$, positivity and unit bounds of both witnesses, and that the comparison is a real-part lower bound, not merely a nonzero absolute gap.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Kaplansky.kaplansky_quasitrace_counterexample` in the challenge file [lean/ComparatorChallenges/KaplanskyQuasitrace.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KaplanskyQuasitrace.lean#L39-L49), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KaplanskyQuasitrace.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- U. Haagerup, *Quasitraces on exact C\*-algebras are traces*, C. R. Math. Rep. Acad. Sci. Canada 36 (2014), 67–92 (published version not read): abstract; read in [arXiv:1403.7653](https://arxiv.org/abs/1403.7653).
- OpenAI, *A counterexample to Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-Kaplanskys-quasitrace-conjecture-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
