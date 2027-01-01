# Asymptotically minimal maxima of real Littlewood polynomials, as a statement

This is the statement that for every $\eta>0$ there is an integer $N_0\geq1$ such that for every integer $N\geq N_0$ there are signs $\varepsilon_0,\ldots,\varepsilon_{N-1}\in\{-1,1\}$ with $|\sum_{k=0}^{N-1}\varepsilon_k z^k|\leq(1+\eta)\sqrt{N}$ at every complex $z$ with $|z|=1$. This is a uniform **upper** bound; it gives no pointwise lower bound near $\sqrt{N}$.

Hayman and Lingham (2019) record, as their Problem 4.13, that some polynomial $P(z)=\sum_{k=1}^n\varepsilon_kz^k$ with $\varepsilon_k=\mp1$ has $\max_{|z|=1}|P(z)|<C_1\sqrt n$, and ask whether it is "necessarily true that $C_1>1+A$", "where $A$ is a positive absolute constant"; their update reads "No progress on this problem has been reported to us." Erdélyi (2026) claims, in a preprint, the lower bound $\max|P_n|^2\geq n+1+\tfrac1{38}n^{1/3}$ for degree $n$, "Making a progress in an Erdös problem dating back to 1957". Asymptotically minimal maxima, answering that question negatively, have been claimed in an OpenAI preprint, "Asymptotically minimal maxima of real Littlewood polynomials" (23 September 2026).

## Depends on

- [Littlewood polynomials](is-littlewood-polynomial.md)

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.AsymptoticallyMinimalLittlewood.main` in the challenge file [lean/ComparatorChallenges/AsymptoticallyMinimalLittlewood.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/AsymptoticallyMinimalLittlewood.lean#L13-L19), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/AsymptoticallyMinimalLittlewood.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/076.md)
- W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Problem Books in Mathematics, Springer (2019), <https://doi.org/10.1007/978-3-030-25165-9>: Problems 4.13 and 4.31; read in the draft [arXiv:1809.07200v2](https://arxiv.org/abs/1809.07200v2); the published book was not read.
- T. Erdélyi, *On an Erdős problem about the maximum modulus of Littlewood polynomials on the unit circle*, [arXiv:2608.00744](https://arxiv.org/abs/2608.00744) (2026): abstract. The source is a preprint; no published version is listed.
- OpenAI, *Asymptotically minimal maxima of real Littlewood polynomials* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
