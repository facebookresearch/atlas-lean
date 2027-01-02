# The Charles–Goren–Lauter walk with endpoint output

Fix distinct primes $p$ and $\ell$ with $p\equiv 1\pmod{12}$. Let $k=\overline{\mathbb{F}}_p$, let $V$ be the set of supersingular $j$-invariants over $k$, and choose a representative elliptic curve $E_j$ over $k$ for each $j\in V$, with $j(E_j)=j$. Fix a start vertex $j_0\in V$, an integer $n\ge 1$, and a [CGL step labeling](cgl-step-labelings.md) at $j_0$. Write $D=\{0,\ldots,\ell-1\}$ for its digit alphabet.

For each word $d=(d_1,\ldots,d_n)\in D^n$, let $\operatorname{walk}_n(d)$ be the [admissible nonbacktracking edge walk](cgl-digits-and-nonbacktracking-walks.md) read from $d$. The first digit selects one of the designated outgoing edges at $j_0$; each later digit selects an outgoing edge other than the dual of the edge just taken. If $v_0=j_0,v_1,\ldots,v_n$ are the successive vertices of this walk, the **endpoint function** for the fixed data is

$$
h\colon D^n\longrightarrow\mathbb{F}_{p^2},\qquad h(d)=v_n.
$$

All vertices lie in $\mathbb{F}_{p^2}$ by Theorem 47(1) of De Feo's notes. The output is the final $j$-invariant itself, without a further map to $\mathbb{F}_p$. The input is a word of exactly $n$ digits; initial zero digits are read like any other digits. When $\ell=2$, this is a binary word of length $n$, as in the edge-reading rule illustrated by Figure 10.

## Depends on

- [Supersingular l-isogeny graphs](supersingular-isogeny-graph.md)
- [Step labelings for the Charles–Goren–Lauter walk](cgl-step-labelings.md)
- [Digits encode admissible nonbacktracking CGL walks](cgl-digits-and-nonbacktracking-walks.md)

## Remarks

Section 13 of De Feo's notes describes the deterministic edge-reading rule and takes the arrival vertex as output. The fixed length and the restriction to $\ell$ designated first edges are conventions of this definition. The cited version is an unrefereed arXiv version of the lecture notes.

## Sources

- Luca De Feo, [Mathematics of Isogeny Based Cryptography](https://arxiv.org/html/1711.04062v1) (2017), Section 11, Theorem 47(1), and Section 13, opening construction and Figure 10.
