# The left query of the Post correspondence encoding

Let $(u_i,v_i)_{1\le i\le\ell}$ be a [Post correspondence instance](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md) with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md) over a finite alphabet $\Sigma$. Introduce fresh index letters $I=\{I_1,\ldots,I_\ell\}$ and fresh markers $h,h_\infty,c,s,s',s_\infty,b,b'$. Here $h,c,s,b$ denote the paper's hash, hollow square, dollar and solid square. Take also a disjoint hatted copy of this alphabet; a hat on a word or set acts letter by letter.

For a nonempty word $w=a_1\cdots a_k$, write $D(w)$ for the word obtained by following each letter except the last by $sb$, and the last by $s'b'$. Set $U_i=D(u_i)$ and let $V_i$ be the hatted reversal of $D(v_i)$. The four languages below use juxtaposition for concatenation and superscript $+$ for one or more repetitions:

$$
L_I=(c h I)^+,\qquad \widehat L_I=(\widehat I\,\widehat h\,\widehat c)^+,
\qquad L_a=\{U_1,\ldots,U_\ell\}^+,\qquad \widehat L_a=\{V_1,\ldots,V_\ell\}^+.
$$

Here $\widehat L_I$ and $\widehat L_a$ name the indicated languages; their order is as displayed. The Boolean [conjunctive regular path query](crpqs-under-injective-semantics.md) $Q_1$ has four atoms incident to $x$ that carry these languages:

$$
y_1\xrightarrow{L_I}x,\qquad y_2\xrightarrow{\widehat L_a}x,\qquad x\xrightarrow{\widehat L_I}z_1,\qquad x\xrightarrow{L_a}z_2.
$$

It also has the following eight marker atoms (a word as label denotes its singleton language):

$$
x\xrightarrow{c}x',\quad x\xrightarrow{\widehat b}x',\quad x'\xrightarrow{\widehat c}x,\quad x'\xrightarrow{b}x,
$$

$$
y'_1\xrightarrow{h_\infty}y_1,\quad y'_2\xrightarrow{\widehat s_\infty}y_2,\quad z_1\xrightarrow{\widehat h_\infty\,\widehat h}z'_1,\quad z_2\xrightarrow{s_\infty s}z'_2.
$$

The query is the conjunction of all twelve atoms, with every variable existentially quantified. The two index languages encode choices of tiles; the other two encode choices of upper and lower words. The alphabet of the query depends on the input instance.

## Depends on

- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Language denoted by a regular expression](../../../../TheoryOfComputation/regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

None (definition).

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), Appendix D, Figure 11 and the displayed definitions of $U_i,V_i,Q_1$ and its four languages. The display here includes the marker atoms omitted from the outline in §5.
