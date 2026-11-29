# Reciprocal sums of sets without three-term progressions

Let $A$ be a set of positive integers containing no three distinct terms
$a,a+d,a+2d$ with $d>0$. Then

$$
\sum_{n\in A}\frac1n<\infty.
$$

More generally the conclusion holds if $A$ contains only finitely many
nontrivial three-term arithmetic progressions. Equivalently, divergence of
the reciprocal sum forces infinitely many such progressions. For the
corresponding statement covering progressions of every finite length, see
[Arithmetic progressions from divergent reciprocals](../../../Combinatorics/additive-combinatorics/progressions-dense-sets/divergent-reciprocals-force-arithmetic-progressions.md).
The proof route below uses the quantitative three-term result instead of
that general implication.

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [Roth numbers below every logarithmic power](../../../Combinatorics/additive-combinatorics/progressions-dense-sets/bounds-for-roth-numbers/roth-number-log-power-decay-holds.md), a stronger counting input than is needed here.

## Expansion

Relate $\#(A\cap[1,N])$ to the existing Roth-number convention on
$\{0,\ldots,N-1\}$ by translation. Specialize the logarithmic-power bound
to exponent $2$, or expand Bloom–Sisask's original exponent $1+c>1$.
Add the partial-summation bridge and the integrable tail estimate. For the
finite-progression version, remove the finite set of elements in those
progressions and show that this does not change summability. Link these
prerequisites before exposing the final theorem as a proof task.

## Sources

- Yufei Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure
  and Randomness*, Cambridge University Press (2023), §0.2, the discussion
  after Conjecture 0.2.5 stating the proved $k=3$ case. Readable author's
  manuscript, Chapter 0, p. 7 (pagination differs from the published book):
  <https://yufeizhao.com/gtacbook/0.pdf>.
- Thomas F. Bloom and Olof Sisask, *Breaking the logarithmic barrier in
  Roth's theorem on arithmetic progressions*, Theorem 1.1 and Corollary 1.2:
  <https://arxiv.org/abs/2007.03528v2>.
  This is the original preprint; Corollary 1.2 and its proof explicitly give
  the reciprocal-sum and finite-progression consequences.
