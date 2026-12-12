# Lazy butterfly $(X,Y)\mapsto(X+Y,\,W(X-Y))$ on redundant residues

Let $\beta,p,W,W',X,Y\in\mathbb N$ satisfy

$$
4p<\beta,\qquad 0<W<p,\qquad W'=\left\lfloor\frac{W\beta}{p}\right\rfloor,
\qquad X<2p,\quad Y<2p.
$$

Set $s=X+Y$ and replace it by $s-2p$ when $s\ge2p$. Put

$$
t=X+2p-Y,
\qquad
q=\left\lfloor\frac{W't}{\beta}\right\rfloor,
\qquad
y=\bigl((Wt\bmod\beta)-(qp\bmod\beta)\bigr)\bmod\beta,
$$

where the final remainder is computed in the integers and then converted to a natural number. Then $0<W'<\beta$; the unadjusted sum, $X+2p$, $t$, $q$, and both low product words are below $\beta$; and the products $W't$, $Wt$, and $qp$ are below $\beta^2$. The difference word satisfies $0<t<4p$, and the two outputs satisfy

$$
0\le s<2p,
\qquad
0\le y<2p,
$$

with

$$
s\equiv X+Y\pmod p,
\qquad
y\equiv W(X-Y)\pmod p.
$$

The second congruence is interpreted in the integers.

## Remarks

The source's claims beyond the statement above. In Harvey's number-theoretic transform the butterfly “computes $(X,Y)\mapsto(X+Y,W(X-Y))$ for some fixed root of unity $W\in\mathbb F_p$” (§1, p. 2). For the implementation, “Pseudocode for the resulting butterfly is shown in Algorithm 3” (§3). Harvey notes that this butterfly form appears if one switches “from a ‘decimation-in-frequency’ transform to a ‘decimation-in-time’ transform” (§4).

## Sources

- D. Harvey, "Faster arithmetic for number-theoretic transforms", *Journal of Symbolic Computation* 60 (2014), 113–119, doi:10.1016/j.jsc.2013.09.002; arXiv:1205.2926v2, §3, Algorithm 3 and Theorem 2.
