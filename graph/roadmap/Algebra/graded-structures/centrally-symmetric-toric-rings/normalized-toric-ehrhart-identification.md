# The normal toric ring is the Ehrhart ring in column-lattice coordinates

Let $K$ be a field, let $1\le d\le n$, and let $A=[a_1\ \cdots\ a_n]\in\mathbb Z^{d\times n}$ have rank $d$ over $\mathbb Q$. Set $L=\sum_{i=1}^n\mathbb Z a_i$. Let $B\in\mathbb Z^{d\times d}$ have columns forming a $\mathbb Z$-basis of $L$, and put $c_i=B^{-1}a_i\in\mathbb Z^d$ for $1\le i\le n$. Use indeterminates $t_1,\ldots,t_d,s$ for the original coordinates and $x_1,\ldots,x_d,s$ for the normalized coordinates. For $u,v\in\mathbb Z^d$ write $t^u=\prod_{k=1}^d t_k^{u_k}$ and $x^v=\prod_{k=1}^d x_k^{v_k}$. Define $K[A^{\pm}]=K[s,\,st^{a_i},\,st^{-a_i}\mid 1\le i\le n]\subseteq K[t_1^{\pm1},\ldots,t_d^{\pm1},s]$ and $R=K[s,\,sx^{c_i},\,sx^{-c_i}\mid 1\le i\le n]\subseteq K[x_1^{\pm1},\ldots,x_d^{\pm1},s]$. Assume $R$ is integrally closed in its fraction field. Set $P=\operatorname{conv}(\{0\}\cup\{c_i,-c_i:1\le i\le n\})\subseteq\mathbb R^d$ and $BP=\{Bv:v\in P\}$. For $Q=P$ or $Q=BP$ and any integer $j\ge 0$, write $jQ=\{jq:q\in Q\}$, so $0Q=\{0\}$. The assignment $s^j t^u\mapsto s^j x^{B^{-1}u}$ on monomials of $K[A^{\pm}]$, for which $u\in L$ and $j\ge 0$, extends $K$-linearly to a graded $K$-algebra isomorphism from $K[A^{\pm}]$ onto $R$, with both gradings given by the exponent of $s$. In every degree $j\ge 0$ it carries the $K$-basis $\{s^j t^u:u\in j(BP)\cap L\}$ onto the $K$-basis $\{s^j x^v:v\in jP\cap\mathbb Z^d\}$. Thus $R$ is the Ehrhart ring of $P$ in $\mathbb Z^d$, namely the graded subalgebra with these normalized monomial bases.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Lattice polytope spanned by integer points](../../../Combinatorics/polytopes-simplicial-complexes/unimodality-of-h-vectors/lattice-polytope.md)

## Proof depends on

- [The height-one configuration generates the column lattice times the height lattice](height-one-configuration-lattice.md)
- [Normality gives a fixed-length decomposition in each dilate](normal-configuration-dilate-decomposition.md)

## Sources

- Hidefumi Ohsugi and Takayuki Hibi, Centrally symmetric configurations of integer matrices, Nagoya Mathematical Journal 216 (2014), 153–170, doi:10.1215/00277630-2857555; arXiv:1105.4322v1, configuration construction, p. 1; Corollary 1.5, p. 3; Ehrhart-ring identification in the proof of Theorem 2.15, p. 7.
