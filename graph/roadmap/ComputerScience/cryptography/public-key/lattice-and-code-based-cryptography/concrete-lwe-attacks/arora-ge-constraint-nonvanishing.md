# Nonvanishing of a noiseless Arora–Ge linearized constraint

Let $q$ be prime, $F=\mathbb Z/q\mathbb Z$, and let $n\ge 1$ and $d\ge 0$ be integers with $D=2d+1<q$. Define $P(T)=T\prod_{j=1}^{d}(T+j)(T-j)$ in $F[T]$, interpreting the integers as residues and the empty product as $1$. Fix $u\in F^n$ and take $a=(a_1,\ldots,a_n)$ and $z=(z_1,\ldots,z_n)$ to be disjoint tuples of indeterminates. For $v\in\mathbb Z_{\ge 0}^n$, write $|v|=\sum_{j=1}^n v_j$ and $z^v=\prod_{j=1}^n z_j^{v_j}$. Define the coefficient polynomials $C_v(a)$ by

$$
P\!\left(\sum_{j=1}^n a_j(u_j-z_j)\right)=\sum_{|v|\le D}C_v(a)z^v.
$$

Let $y_v\in F$ for every such $v$, with $y_0=1$ for the zero index. For each $1\le i\le n$, let $e_i$ be the index with a $1$ in position $i$ and zeros elsewhere. If $y_{e_i}\ne u_i$ for at least one $i$, then $\sum_{|v|\le D} C_v(a)y_v$ is nonzero as a formal polynomial in $F[a_1,\ldots,a_n]$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sanjeev Arora and Rong Ge, "New Algorithms for Learning in Presence of Errors", ICALP 2011, LNCS 6755, doi:10.1007/978-3-642-22006-7_34. ECCC TR10-066 revision 1, https://eccc.weizmann.ac.il/report/2010/066/revision/1/download/, Section 3, Equation (9), proof of Theorem 3.3 and Equation (11), Lemma 3.4 (pp. 8–9), and Appendix D (p. 19).
