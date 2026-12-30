# Quantified bi-Lipschitz equivalence without a linear isomorphism, as a statement

This is the statement that there are separable real Banach spaces $X,Y$ and a bijection $\Psi:X\to Y$ such that for every $s,t\in X$,

$$\frac4{21}\|s-t\|\le\|\Psi(s)-\Psi(t)\|\le\frac{76}{25}\|s-t\|.$$

No bounded real-linear isomorphism with bounded inverse identifies $X$ with $Y$. The space $X$ admits a real-linear isometric embedding of $c_0(\ell_2)$, while $Y$ admits no bounded real-linear map $T:c_0(\ell_2)\to Y$ with $\|Tx\|\ge a\|x\|$ for all $x$ and some $a>0$. Here $c_0(\ell_2)$ consists of sequences of real square-summable sequences tending to zero in their Hilbert norm, equipped with the supremum norm.

Kalton (2008) states as "Problem 3. Let X and Y be separable Banach spaces which are Lipschitz isomorphic; are X and Y linearly isomorphic?", recalls that non-separable counterexamples are known, and writes that Problem 3 "is open for separable spaces". A negative answer has been claimed in an OpenAI preprint, "Lipschitz Equivalent Separable Banach Spaces Need Not Be Linearly Isomorphic" (24 September 2026).

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.LipschitzCounterexample.main` in the challenge file [lean/ComparatorChallenges/LipschitzEquivalence.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LipschitzEquivalence.lean#L28-L39), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LipschitzEquivalence.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/324.md)
- N. J. Kalton, *The nonlinear geometry of Banach spaces*, Rev. Mat. Complut. 21 (2008), 7–60, <https://doi.org/10.5209/rev_REMA.2008.v21.n1.16426>: Problem 3 and the discussion after it; read in the copy at <http://kaltonmemorial.missouri.edu/assets/docs/rmc2008.pdf>.
- OpenAI, *Lipschitz Equivalent Separable Banach Spaces Need Not Be Linearly Isomorphic* (24 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Lipschitz-Equivalent-Separable-Banach-Spaces-Need-Not-Be-Linearly-Isomorphic-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
