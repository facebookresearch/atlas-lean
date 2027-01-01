# One Littlewood family flat in every finite positive moment, as a statement

This is the statement that there is one family $P_N(z)=\sum_{k=0}^{N-1}\varepsilon_{N,k}z^k$, with real signs $\varepsilon_{N,k}\in\{-1,1\}$ for every $N\in\mathbb N$, such that for each real $p>0$ the normalized Haar integral over the unit circle of $\big||P_N(z)|/\sqrt N-1\big|^p$ tends to zero as $N\to\infty$. Parametrize the circle by $z=e^{2\pi i t}$ for $t\in\mathbb R/\mathbb Z$. At $N=0$ the sign family is empty and the comparator uses real division totalized at zero, which does not affect the limit. The family is chosen before $p$.

Downarowicz and Lacroix (1998) write that "Nobody has proved yet that the merit factors of binary words are bounded", a hypothesis "called the Turyn’s conjecture, or, equivalently, the Erdös $L^4$-norm conjecture". The statement here has been claimed in an OpenAI preprint, "Asymptotically minimal maxima of real Littlewood polynomials" (23 September 2026), which deduces from it that the largest binary merit factor at length $N$ tends to infinity.

## Depends on

- [Littlewood polynomials](is-littlewood-polynomial.md).

## Proof depends on

- [Asymptotically minimal maxima of real Littlewood polynomials, as a statement](asymptotically-minimal-littlewood-maximum.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.AsymptoticallyMinimalLittlewoodFiniteFlatness.main` in the challenge file [lean/ComparatorChallenges/LittlewoodFiniteFlatness.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LittlewoodFiniteFlatness.lean#L19-L35), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LittlewoodFiniteFlatness.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/076.md)
- T. Downarowicz and Y. Lacroix, *Merit factors and Morse sequences*, Theoretical Computer Science 209 (1998), 377–387, <https://doi.org/10.1016/S0304-3975(98)00121-2>: introduction; read in the authors' manuscript, <https://lacroix.univ-tln.fr/Publis_files/Merit-Morse.pdf>.
- OpenAI, *Asymptotically minimal maxima of real Littlewood polynomials* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
