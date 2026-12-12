# The two closed terms representing an unsecured tree

Fix a recursive normal form for a lightface $\Pi^1_1$ predicate. Given $n$, use the total computable
function of the head-sensitive tree test to obtain the code of $D_n$ for its unsecured tree $T_n$.
Set $D=D_n$ in both $F_0$ and $F_1$ below. Write $x*z$ for the λ-term representing the extension of sequence
code $x$ by the entry $z$, chosen so that $\underline s*z$ has a βΩ-normal form beginning with the
variable $z$ for a sequence numeral $\underline s$.

Let $A=\lambda a b.b(a\,a\,b)$, $\Theta=A\,A$, and $G_y=\lambda a x f.[f\,x,\;x\,(\lambda u.u\,\Omega)\,y\,(a\,(x^+)\,f)]$
as in the tail-testing term. For $i=0,1$ put

$$
F_i=\lambda w x y.\,D\,x\,\underline i\,A\,A\,G_y\,\underline 0\,(\lambda z.w\,(x*z)),
\qquad B_i=\Theta F_i.
$$

The two occurrences of $A$ are **separate arguments**. Subscripts in $G_y$ indicate the free $y$ bound
here by $\lambda w x y$. Both $B_i$ are closed; the construction, including the tree test, is uniform
in $n$.

## Depends on

- [A tree test that retains its numeral parameter](head-sensitive-tree-test.md)
- [The λ-term that tests a tail of Church numerals](numeral-tail-term.md)

## Proof depends on

None.

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), §8, paragraph on uniformity after Lemma 8.2 (p. 13), the choice of concatenation and construction (1)–(6) (p. 14).
