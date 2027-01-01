# Almost-everywhere convergence of symmetric Fourier sums in L log L, as a statement

On $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ with normalized Haar measure $m$, let $f:\mathbb T\to\mathbb C$ be almost everywhere strongly measurable with $\int |f|\log(2+|f|)\,dm<\infty$. Write $\widehat f(k)=\int f(x)e^{-ikx}\,dm(x)$. This is the statement that there is one measurable null set $E$ such that for each $x\notin E$ the full sequence $\sum_{k=-N}^{N}\widehat f(k)e^{ikx}$ converges to $f(x)$ as $N\to\infty$. This is ordinary summation, not a Cesàro statement or subsequence assertion.

Lie (2017) poses as his "Main Question" the behaviour of the "(almost everywhere) pointwise convergence of the Fourier Series" between $L^1$, where Kolmogorov's example diverges, and $L^p$ with $p>1$, and records as the best positive results Antonov's space $L\log L\log\log\log L$ and Arias-de-Reyna's larger space QA. Almost-everywhere convergence of the symmetric partial sums for every function in $L\log L$ has been claimed in an OpenAI preprint, "Almost-everywhere Fourier convergence in L log L" (23 September 2026).

## Depends on

- [Symmetric Fourier partial sums](fourier-partial-sum.md)

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.FourierLLogL.paperMain` in the challenge file [lean/ComparatorChallenges/FourierLLogL.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FourierLLogL.lean#L12-L22), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FourierLLogL.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/075.md)
- V. Lie, *Pointwise convergence of Fourier series (I). On a conjecture of Konyagin*, J. Eur. Math. Soc. 19 (2017), 1655–1728, <https://doi.org/10.4171/JEMS/703>: Section 1 (the Main Question and the results recorded after Open Problem A); read in [arXiv:1408.4783](https://arxiv.org/abs/1408.4783).
- OpenAI, *Almost-everywhere Fourier convergence in L log L* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Almost-everywhere-Fourier-convergence-in-L-log-L-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
