# Recursive shape indices and the Yule second-moment recursion

For every nonempty finite set of distinct leaf labels, the concrete Yule tree weights are nonnegative and sum to one. For at least two leaves, the root splits into an unordered pair of subtrees: even when its subtrees have equal sizes, ordering the split counts the tree twice.

**Yule splitting rule.** Let $P_Y$ be the Yule distribution on rooted binary trees with leaf set $\{1,\dots,n\}$. If $\emptyset\ne S_k\subsetneq\{1,\dots,n\}$ has $|S_k|=k$, $T_k$ is a tree on $S_k$ and $T'_{n-k}$ a tree on the complement, then the tree $T_k\,\widehat{\ }\,T'_{n-k}$ obtained by joining them at a new root has

$$P_Y\big(T_k\,\widehat{\ }\,T'_{n-k}\big)=\frac{2}{(n-1)\binom{n}{k}}\,P_Y(T_k)\,P_Y(T'_{n-k}).$$

**Recursive shape index.** A shape index $I$ is invariant under relabeling the leaves. It is *recursive* if there is a symmetric function $f_I$ with

$$I\big(T_k\,\widehat{\ }\,T'_{n-k}\big)=I(T_k)+I(T'_{n-k})+f_I(k,n-k).$$

**Proposition (second-moment recursion).** If $I$ is recursive and $I_n$ denotes its value on a Yule tree with $n$ leaves, then for every $n\ge 2$

$$E_Y(I_n^2)=\frac{1}{n-1}\sum_{k=1}^{n-1}\Big(2E_Y(I_k^2)+4f_I(k,n-k)E_Y(I_k)+2E_Y(I_k)E_Y(I_{n-k})+f_I(k,n-k)^2\Big).$$

If moreover $E_Y(I_1)=0$, then with $\varepsilon_I(a,b-1)=f_I(a,b)-f_I(a,b-1)$ and $R_I(n-1)=E_Y(I_n)-E_Y(I_{n-1})$ this telescopes to a first-order recursion

$$E_Y(I_n^2)=\frac{n}{n-1}E_Y(I_{n-1}^2)+\frac{4}{n-1}\sum_{k=1}^{n-2}\varepsilon_I(k,n-1-k)E_Y(I_k)+\frac{4}{n-1}f_I(n-1,1)E_Y(I_{n-1})$$

$$\qquad+\frac{2}{n-1}\sum_{k=1}^{n-2}E_Y(I_k)R_I(n-k-1)+\frac{f_I(n-1,1)^2}{n-1}+\frac{1}{n-1}\sum_{k=1}^{n-2}\big(f_I(k,n-k)^2-f_I(k,n-k-1)^2\big).$$

## Remarks

The source's claims beyond the statement above.

- Cardona, Mir and Rosselló (2012), Section 4 (The variance of Sackin’s index), proof of Theorem 4.1: as shown earlier, Sackin’s index meets the hypotheses of Corollary 1, with $f_{S}(k,n-k)=n$.
- Cardona, Mir and Rosselló (2012), Section 5 (The variance of the total cophenetic index $\Phi$): hence $\Phi$ counts as a recursive shape index, with $f_{\Phi}(k,n-k)=\binom{k}{2}+\binom{n-k}{2}$ and, in particular, $\varepsilon_{\Phi}(k,n-k-1)=n-k-1$.
- Cardona, Mir and Rosselló (2012), Section 7 (The variance of Colless’ index): in particular, Colless’ index counts as a recursive shape index, with $f_{C}(a,b)=|b-a|$.

## Sources

- Gabriel Cardona, Arnau Mir and Francesc Rosselló, *Exact formulas for the variance of several balance indices under the Yule model*, [arXiv:1202.6573v2](https://arxiv.org/pdf/1202.6573v2). The tree weights and splitting rule are in §2.1, equation (1) and Lemma 1 (p. 4); the moment formulas are in §3, Lemma 3 and Corollary 1 (pp. 6–9). Permanent identifier: <https://doi.org/10.48550/arXiv.1202.6573>. Lemma 1 uses a subset of the standard label set and its complement; the same rule holds on arbitrary disjoint nonempty finite label sets.
