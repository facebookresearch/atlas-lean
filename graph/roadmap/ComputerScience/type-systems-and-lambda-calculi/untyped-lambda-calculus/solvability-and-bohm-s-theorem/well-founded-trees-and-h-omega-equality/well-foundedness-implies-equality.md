# Well-founded subtrees give equal λ-terms

Fix a lightface $\Pi^1_1$ predicate in recursive normal form, an input $n$, and the two closed terms
$B_0,B_1$ constructed from its tree $T_n$ of unsecured sequences. For **every** finite sequence $s$
of natural numbers, if the subtree $T_n(s)$ has no infinite branch, then

$$
B_0\,\underline s=_\omega B_1\,\underline s.
$$

The argument $\underline s$ is the Church numeral for the code of $s$. The quantifier includes $s\notin T_n$,
where the subtree is empty.

## Depends on

- [Well-founded recursive trees of finite sequences](recursive-trees.md)
- [The two closed terms representing an unsecured tree](barendregt-terms.md)
- [Equality in the sensible λ-theory Hω](closed-term-equality.md)

## Proof depends on

- [Unfolding the two terms at a sequence](unfolding-at-a-sequence.md)
- [Equality on a tail of the Church numerals](equality-on-numeral-tails.md)

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), Theorem 8.5, p. 15 (bar induction and Lemma 8.4).
