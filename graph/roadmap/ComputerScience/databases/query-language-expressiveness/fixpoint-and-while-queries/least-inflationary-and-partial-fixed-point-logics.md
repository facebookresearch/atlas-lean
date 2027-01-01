# Least, inflationary and partial fixed point logics

Let $U$ be a finite set. An *operator* on $U$ is a map $F : \wp(U) \to \wp(U)$; it is *monotone* if $X \subseteq Y$ implies $F(X) \subseteq F(Y)$. Let $X^0 = \varnothing$ and $X^{i+1} = F(X^i)$.

- If $F$ is monotone, it has a least fixed point $\mathrm{lfp}(F)$ ([Knaster–Tarski](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)), which is the union of the sets $X^i$ ([Kleene iteration on a lattice without infinite ascending chains](../../../../Order/fixed-points-domain-theory/lfp-eq-i-sup-iterate-of-well-founded-gt.md)).
- The *inflationary fixed point* $\mathrm{ifp}(F)$ is the union of the sets $Y^i$, where $Y^0 = \varnothing$ and $Y^{i+1} = Y^i \cup F(Y^i)$.
- The *partial fixed point* $\mathrm{pfp}(F)$ is $X^n$ if $X^n = X^{n+1}$ for some $n$, and $\varnothing$ if $X^n \ne X^{n+1}$ for all $n \le 2^{|U|}$.

Let $\sigma$ be a relational vocabulary of [first-order logic on finite structures](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/first-order-logic-on-finite-structures.md), $R \notin \sigma$ a $k$-ary relation symbol, and $\varphi(R, \vec x)$ a formula of vocabulary $\sigma \cup \{R\}$ with $|\vec x| = k$. On a finite $\sigma$-structure $\mathfrak A$ with universe $A$, it gives the operator $F_\varphi(X) = \{\vec a \in A^k \mid \mathfrak A \models \varphi(X/R, \vec a)\}$, where $R$ is interpreted as $X$.

- The logics IFP and PFP extend first-order logic by the formulas $[\mathrm{ifp}_{R,\vec x}\,\varphi(R, \vec x)](\vec t)$ and $[\mathrm{pfp}_{R,\vec x}\,\varphi(R, \vec x)](\vec t)$, for a tuple $\vec t$ of $k$ terms, whose free variables are those of $\vec t$. Their semantics is $\mathfrak A \models [\mathrm{ifp}_{R,\vec x}\,\varphi](\vec a)$ if and only if $\vec a \in \mathrm{ifp}(F_\varphi)$, and likewise for pfp.
- The logic LFP extends first-order logic by the formulas $[\mathrm{lfp}_{R,\vec x}\,\varphi(R, \vec x)](\vec t)$ for formulas $\varphi$ *positive* in $R$, that is, with no occurrence of $R$ under an odd number of negations; then $F_\varphi$ is monotone, and $\mathfrak A \models [\mathrm{lfp}_{R,\vec x}\,\varphi](\vec a)$ if and only if $\vec a \in \mathrm{lfp}(F_\varphi)$.

Fixed point formulas are taken without free variables beyond $\vec x$ (parameters).

## Depends on

- [First-order logic on finite structures and the queries it defines](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/first-order-logic-on-finite-structures.md)
- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)
- [Kleene iteration reaches the least fixed point under the ascending chain condition](../../../../Order/fixed-points-domain-theory/lfp-eq-i-sup-iterate-of-well-founded-gt.md)

## Proof depends on

None.

## Related topics

- [First-order logic with least fixed points on finite structures](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/first-order-logic-with-least-fixed-points-on-finite-structures.md), where the formulas may have parameters.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, page numbers of the author's PDF <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>, Section 10.1, Definition 10.1, Theorem 10.2 and the inflationary and partial fixed points, pp. 178–180; Section 10.2, Definitions 10.4 and 10.6 and Lemma 10.7, pp. 180–182, and the remark on parameters, p. 184.
