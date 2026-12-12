# Equality of the constructed terms forces well-foundedness

Fix a lightface $\Pi^1_1$ predicate in recursive normal form and an input $n$. Let $T_n$ be its unsecured
tree and $B_0,B_1$ the closed terms constructed for $T_n$. For **every** finite sequence $s$ of natural
numbers, if

$$
B_0\,\underline s=_\omega B_1\,\underline s,
$$

then the subtree $T_n(s)$ is well founded. Here $\underline s$ represents the code of $s$ as a Church
numeral, and $T_n(s)$ is empty if $s\notin T_n$.

## Depends on

- [Well-founded recursive trees of finite sequences](recursive-trees.md)
- [The two closed terms representing an unsecured tree](barendregt-terms.md)
- [Equality in the sensible λ-theory Hω](closed-term-equality.md)

## Proof depends on

- [Every Hω equation has a cascaded proof](existence-of-cascaded-proofs.md)
- [Ordinal of an Hω proof](proof-ordinal.md)
- [Recovering closed arguments from a cascaded proof](recovery-of-closed-arguments.md)
- [Hω equality preserves Böhm trees up to η](bohm-tree-invariant.md)
- [A tree test that retains its numeral parameter](head-sensitive-tree-test.md)
- [Unfolding the two terms at a sequence](unfolding-at-a-sequence.md)

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), Theorem 8.6, pp. 15–17 (induction on a cascaded proof, using Lemma 7.6).
