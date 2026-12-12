# A tree test that retains its numeral parameter

For the unsecured tree $T_n$ of a fixed input $n$ in the recursive normal form of a $\Pi^1_1$ predicate,
there is a closed term $D$ with all three properties below. Underlining denotes the Church numeral
for a natural number (in particular, for a sequence code); $K^*=\lambda a b.b$.

1. For a variable $x$ and every numeral $\underline m$, the open term $D\,x\,\underline m$ has a βΩ-normal
   form with head variable $x$ and with $\underline m$ occurring as a subterm.
2. For every sequence code $s$, $D\,\underline s=_\omega K^*$ if $s\in T_n$, and $D\,\underline s=_\omega\Omega$
   otherwise.
3. If $s\in T_n$, then $D\,\underline s$ reduces to $K^*$ by a sequence of **head weak β-contractions**.

## Depends on

- [Representing a Π¹₁ predicate by its unsecured trees](unsecured-tree-representation.md)
- [Equality in the sensible λ-theory Hω](closed-term-equality.md)
- [Weak βΩ-reduction](weak-beta-omega-reduction.md)

## Proof depends on

- [A λ-term testing membership in an unsecured tree](tree-membership-term.md)

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), Lemma 8.3, pp. 13–14.
