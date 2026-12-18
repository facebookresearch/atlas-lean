# Extension lemma for equivalences on process terms

Let $\Sigma \subseteq \Sigma'$ be signatures, that is, sets of operation symbols with specified arities, with the same arities for the shared symbols. Write $W_\Sigma$ and $W_{\Sigma'}$ for their respective sets of finite terms without variables, identifying each term over $\Sigma$ with the same term over $\Sigma'$.

Let $R$ on $W_\Sigma$ and $R'$ on $W_{\Sigma'}$ be equivalence relations with $R \subseteq R'$. Let $S$ be an equivalence relation on $W_{\Sigma'}$ satisfying the following conditions:

1. $S$ is a conservative extension of $R$: for $p,q \in W_\Sigma$, if $p\mathrel{S}q$ then $p\mathrel{R}q$.
2. $R' \subseteq S$.
3. Each $t \in W_{\Sigma'}$ has a normal form $\mathrm{nf}(t) \in W_\Sigma$ with $t\mathrel{R'}\mathrm{nf}(t)$. Here a normal form expresses $t$ using only the operations of $\Sigma$, with all the extra operations of $\Sigma'$ eliminated.

Then $R'=S$.

## Depends on

- [Terms of a first-order language](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) with the empty set of variables
- [Equivalence relation](../../../Order/ordered-sets/equivalence-relation.md)

## Sources

- M. Hennessy and R. Milner, "Algebraic laws for nondeterminism and concurrency", *Journal of the ACM* 32(1):137–161, 1985, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>, §3 (p. 143, terms over a signature) and Appendix B (p. 156, Definition B1 and the Extension Lemma).
