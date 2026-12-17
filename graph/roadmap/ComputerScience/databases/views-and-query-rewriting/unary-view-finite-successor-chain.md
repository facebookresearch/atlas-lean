# Unary-view successor checks force a chain from zero to last in finite structures

Let $\sigma$ have one binary relation symbol $\mathit{succ}$ and two unary relation symbols $\mathit{zero}$ and $\mathit{last}$. Use the following unary conjunctive views with inequalities over $\sigma$. In any $\sigma$-structure with nonempty universe, the view at $x$ holds when its defining formula is true at $x$; all variables range over that universe, and $\ne$ denotes distinctness.

$$
\begin{aligned}
O(x)&:=\exists y\,\mathit{succ}(x,y), & I(x)&:=\exists y\,\mathit{succ}(y,x),\\
Z(x)&:=\mathit{zero}(x), & L(x)&:=\mathit{last}(x),\\
B_o(x)&:=\exists y,z\, (\mathit{succ}(x,y)\land\mathit{succ}(x,z)\land y\ne z),\\
B_i(x)&:=\exists y,z\, (\mathit{succ}(y,x)\land\mathit{succ}(z,x)\land y\ne z),\\
B_\ell(x)&:=\mathit{succ}(x,x),\\
D_Z(x)&:=\exists y\, (\mathit{zero}(x)\land\mathit{zero}(y)\land x\ne y),\\
D_L(x)&:=\exists y\, (\mathit{last}(x)\land\mathit{last}(y)\land x\ne y).
\end{aligned}
$$

Over these views, form the sentence below, where $\forall$, $\lor$, and $\to$ abbreviate expressions using only $\neg$, $\land$, and $\exists$.

$$
\begin{aligned}
\Phi := {} &(\exists x\,Z(x))\;\land\;\forall x\,\bigl[\\
&\neg(B_o(x)\lor B_i(x)\lor B_\ell(x)\lor D_Z(x)\lor D_L(x))\\
&\land (Z(x)\to O(x)\land\neg I(x))\land (L(x)\to\neg O(x))\\
&\land (O(x)\to I(x)\lor Z(x))\land (I(x)\to O(x)\lor L(x))\bigr].
\end{aligned}
$$

In every finite $\sigma$-structure satisfying $\Phi$, there is a unique sequence of pairwise distinct elements $a_0,\ldots,a_m$, with integer $m\ge 1$, such that $Z(a_0)$, $L(a_m)$, and $\mathit{succ}(a_j,a_{j+1})$ for every integer $0\le j<m$. Moreover, $\mathit{zero}$ and $\mathit{last}$ are interpreted as the singleton sets $\{a_0\}$ and $\{a_m\}$, respectively.

## Depends on

- [First-order queries over unary conjunctive views](first-order-unary-conjunctive-view-queries.md)
- [Conjunctive queries with inequalities](../conjunctive-queries/conjunctive-queries-with-inequalities.md)

## Proof depends on

None.

## Sources

- James Bailey, Guozhu Dong and Anthony Widjaja To, "Logical Queries over Views: Decidability and Expressiveness", ACM Transactions on Computational Logic 11(2) (2010), doi:10.1145/1656242.1656243; arXiv:0803.2559v1, Section 5, proof of Theorem 5.1, pp. 21–22 (successor-chain construction and local endpoint checks).
