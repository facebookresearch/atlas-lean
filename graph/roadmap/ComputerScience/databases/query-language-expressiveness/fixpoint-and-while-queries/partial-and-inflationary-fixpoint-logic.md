# Partial and inflationary fixpoint logic

Relational calculus formulas are evaluated here under the active-domain semantics. Let $\mathbf R$ be a database schema, let $T$ be an $m$-ary relation name not in $\mathbf R$, and let $\varphi(T)$ be a formula using $T$ and relations of $\mathbf R$, with $m$ free variables. For an instance $I$ over $\mathbf R$ and an $m$-ary relation $J$, write $\varphi(J)$ for the result of evaluating $\varphi$ on the instance over $\mathbf R \cup \{T\}$ that agrees with $I$ on $\mathbf R$ and gives $T$ the value $J$.

- The *partial fixpoint* $\mu_T(\varphi(T))$ on $I$ is the limit, if it exists, of the sequence $J_0 = \varnothing$ and $J_n = \varphi(J_{n-1})$ for $n > 0$; it is undefined if the sequence does not converge.
- The *inflationary fixpoint* $\mu^+_T(\varphi(T))$ on $I$ is the limit of the sequence $J_0 = \varnothing$ and $J_n = J_{n-1} \cup \varphi(J_{n-1})$ for $n > 0$. This sequence is increasing, so it converges on every instance.

The formulas of *partial fixpoint logic* $\mathrm{CALC}{+}\mu$ are obtained from atoms by repeated applications of the calculus operators $\exists$, $\forall$, $\vee$, $\wedge$, $\neg$ and of the partial fixpoint operator. If $T$ has arity $m$, $\varphi(T)$ has $m$ free variables and $e_1, \dots, e_m$ are variables or constants, then $\mu_T(\varphi(T))(e_1, \dots, e_m)$ is a formula whose free variables are the variables among $e_1, \dots, e_m$; the scope of the variables of $\varphi(T)$ is the subformula to which $\mu_T$ is applied. Fixpoint operators may be nested.

A $\mathrm{CALC}{+}\mu$ query over $\mathbf R$ is an expression $\{e_1, \dots, e_n \mid \xi\}$, where $\xi$ is a formula whose free variables are those occurring in $e_1, \dots, e_n$, and every occurrence in $\xi$ of a relation name outside $\mathbf R$ is bound to a partial fixpoint operator. On an instance $I$, its answer is undefined if the application of some fixpoint operator in a subformula is undefined. Otherwise the answer is the $n$-ary relation of all tuples $(\nu(e_1), \dots, \nu(e_n))$, over the valuations $\nu$ of $e_1, \dots, e_n$, for which $\xi(\nu(e_1), \dots, \nu(e_n))$ is true.

*Inflationary fixpoint logic* $\mathrm{CALC}{+}\mu^+$ is defined in the same way with $\mu^+$ in place of $\mu$. Its queries are defined on every instance. The queries expressible in $\mathrm{CALC}{+}\mu^+$ are the *fixpoint queries*.

## Depends on

- [Relational calculus and domain independence](../../relational-calculus/relational-calculus-and-domain-independence.md)

## Proof depends on

None.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Section 14.2, pp. 347–353 (the partial fixpoint operator, partial fixpoint logic and its queries, pp. 349–350; the inflationary fixpoint operator and inflationary fixpoint logic, pp. 352–353, and "The set of queries expressible by inflationary fixpoint logic is called the fixpoint queries", p. 353).
