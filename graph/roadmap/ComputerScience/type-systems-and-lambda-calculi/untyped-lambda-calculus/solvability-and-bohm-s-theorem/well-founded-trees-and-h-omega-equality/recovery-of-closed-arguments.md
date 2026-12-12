# Recovering closed arguments from a cascaded proof

Let $m\ge0$, let $M_1,\ldots,M_m,N_1,\ldots,N_m$ be closed terms, and let $u$ be a variable. Each of
$U_1,U_2$ has **exactly** $u$ free; each of $V_1,V_2$ has **at most** $u$ free. Suppose both $V_1 U_1 M_1\cdots M_m$
and $V_2 U_2 N_1\cdots N_m$ are solvable. If there is a cascaded proof, **not ending with the ω-rule**,
of

$$
\lambda u.V_1 U_1 M_1\cdots M_m =_\omega \lambda u.V_2 U_2 N_1\cdots N_m,
$$

then $M_i=_\omega N_i$ for each $1\le i\le m$.

## Depends on

- [Cascaded Hω proofs](cascaded-proofs.md)
- [Equality in the sensible λ-theory Hω](closed-term-equality.md)
- [Head normal forms and solvable terms](../head-normal-forms-and-solvable-terms.md)

## Proof depends on

- [Ordinal of an Hω proof](proof-ordinal.md)

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), Lemma 7.6, p. 12.
