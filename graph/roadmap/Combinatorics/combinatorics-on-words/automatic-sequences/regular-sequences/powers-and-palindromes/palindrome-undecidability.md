# Undecidability of nontrivial palindromes

Fix an integer $k\ge2$. No algorithm decides, given a $k$-regular sequence over $\mathbb Z$ by a finite linear representation, whether it contains a palindrome of length at least two.

## Proof idea

Use the square case of the constant-run construction: from the input $f$, form $g(n)=1+\sum_{j=0}^{n-1}f(j)^2$. If $f(j)=0$, then $g(j)=g(j+1)$, a palindrome of length two. If $f$ never vanishes, $g$ is strictly increasing. The two endpoints of any block of length at least two then differ, so the block cannot be a palindrome. A test for a nontrivial palindrome in $g$ would decide the zero-term problem for $f$.

## Depends on

- [Palindromic factors of a sequence](palindromic-factor.md)
- [$k$-regular sequence](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of a zero term](zero-term-problem.md)
- [From a zero term to a constant run](zero-to-constant-run.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, [*Decidability and $k$-regular sequences*](https://doi.org/10.1016/j.tcs.2022.01.018), *Theoretical Computer Science* 907 (2022), 34–44; [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1.4 and §5, Theorem N and its reference to the proof of Theorem M for squares.
