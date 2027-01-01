# Merging the loops of a conditional

Let $b,c,d_1,d_2$ be tests and $p_1,p_2,q_1,q_2,s$ arbitrary elements of a Kleene algebra with tests. Write $\bar a$ for the complement of a test $a$, and put $E=bc+\bar b\bar c$. Assume $c$ commutes with each of $p_1,p_2,q_1,q_2$. Define the merged guard $D=cd_1+\bar c d_2$ and the merged body $Q=cq_1+\bar c q_2$. Then

$$
sE\bigl(bp_1(d_1q_1)^*\bar d_1+\bar b p_2(d_2q_2)^*\bar d_2\bigr)
=sE(cp_1+\bar c p_2)(DQ)^*\bar D.
$$

In the program transformation, $c$ and $s$ are fresh, and $sE$ is inserted immediately before the original conditional. If the two branches have while-free precomputations $p_1,p_2$ and while-free bodies $q_1,q_2$, the right-hand side is in single-loop normal form.

## Proof

Cancel no factors: prove the equality after the common prefix $s$ and then multiply by $s$ on the left. Put $X=DQ=cd_1q_1+\bar c d_2q_2$. Boolean algebra gives $\bar D=c\bar d_1+\bar c\bar d_2$. For $i\in\{1,2\}$, put $y_i=d_iq_i$, and let $\chi_1=c$, $\chi_2=\bar c$. Each $\chi_i$ commutes with $X$, $y_i$, and $p_i$ by the hypotheses, commutation with complements, and distributivity. Moreover, $\chi_iX=\chi_i y_i$ and $\chi_i\bar D=\chi_i\bar d_i$. Using $a z^*=(az)^*a$ for a test $a$ commuting with $z$, we get

$$
\chi_i X^*\bar D=(\chi_i X)^*\chi_i\bar d_i=(\chi_i y_i)^*\chi_i\bar d_i=\chi_i y_i^*\bar d_i.
$$

Set $u_1=bc$ and $u_2=\bar b\bar c$. Then $Eb=Ec=u_1$ and $E\bar b=E\bar c=u_2$. Also $u_i p_i=u_i p_i\chi_i$ since $u_i\chi_i=u_i$ and $\chi_i$ commutes with $p_i$. Thus the right-hand side after the prefix $s$ expands to the sum of the two terms $u_i p_i y_i^*\bar d_i$. The left-hand side after $s$ expands to the same sum.

## Depends on

- [Kleene algebras with tests](kleene-algebras-with-tests.md)

## Proof depends on

- [Commuting with a test and its complement](commuting-with-a-test-and-its-complement.md)
- [Star commutes with a commuting test](star-commutes-with-a-commuting-test.md)

## Sources

- D. Kozen, "Kleene algebra with tests", *ACM Transactions on Programming Languages and Systems* 19(3):427–443, 1997, author copy <https://www.cs.cornell.edu/~kozen/Papers/kat.pdf>, §3.3, equations (25)–(33) (author-copy pp. 9–10); §2.3, Lemmas 2.3.1–2.3.2.
