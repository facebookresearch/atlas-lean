# A tree test that retains its numeral parameter

Fix a recursive normal form for a lightface $\Pi^1_1$ predicate and use a standard effective coding of
λ-terms. There is a total computable function $d:\mathbb N\to\mathbb N$ such that, for every input
$n$, $d(n)$ is the code of a closed term $D_n$ with all three properties below for the unsecured tree
$T_n$. Write $D=D_n$; underlining denotes a Church numeral, and $K^*=\lambda a b.b$.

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

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), §8, the uniformity paragraph following Lemma 8.2 and Lemma 8.3 with its construction, pp. 13–14.
