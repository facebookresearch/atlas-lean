# Dencker’s truncated signed distance

Let $n\ge 1$ be an integer and $0<h\le 1$. Write $w=(x,\xi)\in\mathbb R^{2n}$, with the Euclidean norm. Let $f:\mathbb R\times\mathbb R^{2n}\to\mathbb R$ be measurable and smooth in $w$ for each $t$. For every integer $k\ge 0$, assume there is a constant $C_k$ independent of $t,w$ such that $|D_w^k f(t,w)|\le C_k h^{k/2-1}$, where $D_w^0 f=f$ and higher derivatives use the Euclidean multilinear operator norm. Assume that for every $w$ and real $t<s$, $f(t,w)>0$ implies $f(s,w)\ge 0$.

For each real $t$, define the disjoint sets

$$
X_+(t)=\{w:\exists s\le t,\ f(s,w)>0\},\qquad X_-(t)=\{w:\exists s\ge t,\ f(s,w)<0\}.
$$

Let $X_0(t)=\mathbb R^{2n}\setminus(X_+(t)\cup X_-(t))$ and $d_0(t,w)=\inf_{z\in X_0(t)}|w-z|$, with $\inf\varnothing=+\infty$. Dencker’s truncated signed distance $\delta_0(t,w)$ is $\min\{d_0(t,w),h^{-1/2}\}$ on $X_+(t)$, the negative of that quantity on $X_-(t)$, and zero on $X_0(t)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Nils Dencker, "The resolution of the Nirenberg–Treves conjecture", Annals of Mathematics 163 (2006), 405–444, doi:10.4007/annals.2006.163.405, Section 3, equations (3.1)–(3.3) and Definition 3.1, pp. 417–418.
