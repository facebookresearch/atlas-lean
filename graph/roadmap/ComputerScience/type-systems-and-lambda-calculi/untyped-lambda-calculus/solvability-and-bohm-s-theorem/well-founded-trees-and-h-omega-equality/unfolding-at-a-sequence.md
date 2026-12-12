# Unfolding the two terms at a sequence

Fix an unsecured tree $T_n$ and its constructed terms $B_0,B_1$. For each $i\in\{0,1\}$ and finite
sequence with numeral $\underline s$, there are two cases. If $s\notin T_n$, then $B_i\,\underline s=_\omega\Omega$.
If $s\in T_n$, then

$$
B_i\,\underline s=_\omega
\lambda y.\,[B_i(\underline s*\underline 0),\; y\,(Z\,(\underline 0^{+})\,(\lambda z.B_i(\underline s*z)))].
$$

Here $*$ appends an entry to a coded sequence, $\underline 0^{+}$ is successor applied to Church zero,
and $Z$ is the tail-testing term whose free $y$ is bound by the displayed abstraction.

## Depends on

- [Equality in the sensible λ-theory Hω](closed-term-equality.md)
- [The two closed terms representing an unsecured tree](barendregt-terms.md)
- [The λ-term that tests a tail of Church numerals](numeral-tail-term.md)

## Proof depends on

- [A tree test that retains its numeral parameter](head-sensitive-tree-test.md)

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), §8, head reductions on pp. 14–15 and the two cases in the proof of Theorem 8.5, p. 15.
