# ClonalOrigin graphs as clonal frames with conversions

Fix a finite nonempty set of sample labels. A clonal frame $C$ consists of a finite rooted tree and a semi-infinite root edge. The tree has one leaf for each sample label, no other leaves, and exactly two children at every non-leaf vertex. With one sample label, the tree consists only of its root, which is also its leaf. The vertices have nonnegative real ages measured backward from the present, strictly increasing toward the root along each tree edge. Regard each tree edge as a separate closed interval between its endpoint ages, with shared vertices identified. If $o$ is the root, the root edge is a copy of $[t(o),\infty)$ attached at its lower endpoint to $o$. Write $t(p)$ for the age of any point $p$ of $C$. Fix a finite nonempty set $B$ of loci, with positive integer length $L_b$ in sites for each $b\in B$. A ClonalOrigin graph is a pair $(C,R)$, where $R$ is a finite, possibly empty, unordered set of conversions. Each conversion is a tuple $(l,u,b,x,y)$, where $l$ lies on a finite tree edge, $u$ lies on a finite tree edge or on the root edge, $t(l)<t(u)$, $b\in B$, and $x,y$ are integers with $1\le x\le y\le L_b$. It joins the younger point $l$ to the older point $u$ for sites $x$ through $y$, inclusive, of locus $b$. Both attachments lie on the clonal frame: nonclonal lineages cannot themselves undergo conversion, and two nonclonal lineages cannot coalesce with each other.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. G. Vaughan, D. Welch, A. J. Drummond, P. J. Biggs, T. George and N. P. French, "Inferring Ancestral Recombination Graphs from Bacterial Genomic Data", Genetics 205 (2017), 857–870, doi:10.1534/genetics.116.193425, Materials and Methods, The ClonalOrigin genealogical model, graph and conversion definitions between equations (1) and (2), Figure 1, and Figure 6 caption (root-edge conversions).
