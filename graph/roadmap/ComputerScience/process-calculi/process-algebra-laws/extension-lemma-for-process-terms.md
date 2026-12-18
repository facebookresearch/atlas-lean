# Extension lemma for equivalences on process terms

Let $\Sigma \subseteq \Sigma'$ be signatures, that is, sets of operation symbols with specified arities, with the same arities for the shared symbols. Write $W_\Sigma$ and $W_{\Sigma'}$ for their respective sets of finite terms without variables, identifying each term over $\Sigma$ with the same term over $\Sigma'$.

Let $R$ be an equivalence relation on $W_\Sigma$ and let $R'$ and $S$ be equivalence relations on $W_{\Sigma'}$. Suppose that

- $R \subseteq R' \subseteq S$;
- for $p,q \in W_\Sigma$, if $p\mathrel{S}q$ then $p\mathrel{R}q$;
- for every $t \in W_{\Sigma'}$ there is a term $u \in W_\Sigma$ with $t\mathrel{R'}u$.

Then $R'=S$.

## Sources

- M. Hennessy and R. Milner, "Algebraic laws for nondeterminism and concurrency", *Journal of the ACM* 32(1):137–161, 1985, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>, §3 (p. 143, terms over a signature) and Appendix B (p. 156, Definition B1 and the Extension Lemma).
