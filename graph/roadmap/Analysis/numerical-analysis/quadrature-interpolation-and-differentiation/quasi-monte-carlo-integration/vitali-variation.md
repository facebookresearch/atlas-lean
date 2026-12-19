# Vitali variation on a cube

For an integer $k\ge1$, let $g:[0,1]^k\to\mathbb R$. In a box $R=\prod_{j=1}^k[a_j,b_j]$ with $0\le a_j<b_j\le1$, write $v_e$ for the vertex with coordinate $b_j$ if $j\in e$ and $a_j$ otherwise. The mixed difference is

$$
\Delta(g;R)=\sum_{e\subseteq\{1,\dots,k\}}(-1)^{k-|e|}g(v_e).
$$

A grid $\mathcal P$ consists of all products of successive closed subintervals from one finite partition of $[0,1]$ in each coordinate. The Vitali variation is

$$
V_{\mathrm{Vit}}(g)=\sup_{\mathcal P}\sum_{R\in\mathcal P}|\Delta(g;R)|\in[0,\infty].
$$

## Sources

- C. Aistleitner and J. Dick, [*Functions of bounded variation, signed measures, and a general Koksma–Hlawka inequality*](https://arxiv.org/pdf/1406.0230v2), Acta Arith. 167 (2015), author version v2, §2, (14)–(16), p. 8.
