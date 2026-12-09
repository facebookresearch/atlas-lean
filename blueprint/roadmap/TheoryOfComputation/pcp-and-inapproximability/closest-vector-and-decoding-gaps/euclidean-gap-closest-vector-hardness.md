# Euclidean closest-vector gap hardness with integral target, as a statement

This is the statement that the closest vector problem in the Euclidean norm is NP-hard to approximate within the factor $n^{1/400}$, where $n$ is the lattice rank: precisely, that the following promise problem is NP-hard under deterministic polynomial-time reductions. An input consists of a dimension $n>0$, a nonsingular integer $n\times n$ basis matrix $B$, an integral target $a\in\mathbb Z^n$ and a positive rational radius $r$; the lattice consists of $Bz$ for $z\in\mathbb Z^n$. The yes promise is $\|Bz-a\|_2\le r$ for some $z$; the no promise is $\|Bz-a\|_2>n^{1/400} r$ for every $z$.

Regev's survey (2009; author's copy of 21 May 2007) records that, for some $c>0$, lattice problems such as the closest vector problem cannot be approximated in polynomial time within $n^{c/\log\log n}$ "unless P = NP or another unlikely event occurs", while for factors such as $\sqrt n$ they lie in $\mathsf{NP}\cap\mathsf{coNP}$ and are "hence unlikely to be NP-hard"; it asks "what can we say about approximation factors in between these two extremes?". OpenAI claims the statement above in its unrefereed preprint *Ten Advances in Mathematics and Theoretical Computer Science* (version of 6 August 2026), Chapter 7, Theorem 1 (p. 184).

Claimed statement: `GapCVP.Comparator.gapCVP400IsNPHard` in `openai/ten-proofs` at commit 94bc0feb states this for the bit-string promise problem `gapCVP400Promise`, with the promises written as $\|Bz-a\|_2^2\le r^2$ and $\|Bz-a\|_2^2>(n^{1/400} r)^2$ over the reals and the integral target stored as a rational vector with all coordinates integral.

## Depends on

- [Binary promise reductions for lattice and decoding problems](promise-reductions-for-lattices-and-linear-codes.md)

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, unrefereed preprint, version of 6 August 2026, Chapter 7, Theorem 1, p. 184, <https://cdn.openai.com/pdf/ten-proofs-oai.pdf>.
- `openai/ten-proofs` at commit 94bc0feb, [`ComparatorChallenges/H_GapCVP.lean`, line 153](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/H_GapCVP.lean#L153): the claimed formal statement `GapCVP.Comparator.gapCVP400IsNPHard`.
- O. Regev, "On the complexity of lattice problems with polynomial approximation factors", in *The LLL Algorithm* (P. Q. Nguyen and B. Vallée, eds.), Springer, 2009, pp. 475–496, <https://doi.org/10.1007/978-3-642-02295-1_15>; abstract and §1 of the author's copy dated 21 May 2007, <https://cims.nyu.edu/~regev/papers/lll.pdf>.
