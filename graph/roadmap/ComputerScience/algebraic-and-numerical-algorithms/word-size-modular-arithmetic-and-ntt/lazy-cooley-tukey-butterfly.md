# Lazy butterfly $(X,Y)\mapsto(X+WY,\,X-WY)$ on redundant residues

Let $\beta,p,W,W',X,Y\in\mathbb N$ satisfy

$$
4p<\beta,\qquad 0<W<p,\qquad W'=\left\lfloor\frac{W\beta}{p}\right\rfloor,
\qquad X<4p,\quad Y<4p.
$$

First replace $X$ by $x=X-2p$ when $X\ge2p$, and otherwise put $x=X$. Set

$$
q=\left\lfloor\frac{W'Y}{\beta}\right\rfloor,
\qquad
t=\bigl((WY\bmod\beta)-(qp\bmod\beta)\bigr)\bmod\beta,
$$

where the final remainder is computed in the integers and then converted to a natural number. Define

$$
X'=x+t,
\qquad
Y'=x+2p-t.
$$

Then $0<W'<\beta$, $x<2p$, $q<\beta$, and $t<2p$. The two low product words and $x+2p$ are below $\beta$; the products $W'Y$, $WY$, and $qp$ are below $\beta^2$. Moreover,

$$
0\le X'<4p,
\qquad
0<Y'<4p,
$$

and

$$
X'\equiv X+WY\pmod p,
\qquad
Y'\equiv X-WY\pmod p.
$$

The second congruence is interpreted in the integers.

## Remarks

The source's claims beyond the statement above. Harvey works in this setting: “We work over $\mathbb F_p = \mathbb Z/p\mathbb Z$ where $p$ is a word-sized prime, and we assume that $p = 1 \pmod L$, where $L = 2^\ell$ is the transform length” (§1). On this butterfly: “In some situations one requires a butterfly of the form $(X,Y)\mapsto(X+WY,X-WY)$. This appears if one switches from a ‘decimation-in-frequency’ transform to a ‘decimation-in-time’ transform. It also appears naturally in the inverse FFT obtained by running Algorithm 1 backwards.” (§4)

## Sources

- D. Harvey, "Faster arithmetic for number-theoretic transforms", *Journal of Symbolic Computation* 60 (2014), 113–119, doi:10.1016/j.jsc.2013.09.002; arXiv:1205.2926v2, §4, Algorithm 4 and Theorem 3.
