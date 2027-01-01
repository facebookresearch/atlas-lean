# Four-path query and finite test for a domino list

Let $P=((u_i,v_i))_{i=1}^n$ with $n\ge1$ and nonempty words over $\{a,b\}$. Use disjoint index and letter symbols

$$I=\{I_1,\ldots,I_n,I_*\},\qquad L=\{L_a,L_b,L_*\}.$$

The stars in subscripts denote end markers, not repetition. Write $L(w)$ for a word with its letters replaced by their $L$ symbols. Add a start symbol $o$. The edge alphabet consists of tagged symbols: $U$ and $V$ each tag any symbol in $I\cup L$, while $X$ tags symbols in $I\cup\{o\}$ and $Y$ tags symbols in $L\cup\{o\}$. Each tagged symbol is a single edge label. A tag on a word applies to every symbol.

The Boolean query $Q_1$ has four path atoms with common variable $r$ and four distinct other variables, all different from $r$.

- From $r$ take a path tagged $U$ with one or more blocks $I_iL(u_i)$ followed by $I_*L_*$. Independently take one from $r$ tagged $V$ using $I_iL(v_i)$ instead, with the same final markers.
- Into $r$ take a path tagged $X$ spelling $I_*$, then one or more ordinary index symbols, then $o$. Independently take one into $r$ tagged $Y$ spelling $L_*$, then one or more ordinary letter symbols, then $o$. Thus in order **outward** from $r$, each of these last two paths has an incoming edge at every position carrying the symbol at that position, from $o$ through its end marker. There is one extra vertex beyond the marker.

Let $m$ be the largest length of any domino word. Define a finite set $B$ of bend words as follows, using either forward tag $T\in\{U,V\}$ throughout the forward part:

- $X(o)$ or $X(I_i)$ for $1\le i\le n$, followed by zero to $m$ ordinary $T$-tagged letters and one $T$-tagged index in $I$;
- $Y(o)$, $Y(L_a)$ or $Y(L_b)$, followed by zero or one $T$-tagged index in $I$ and one $T$-tagged letter in $L$.

Here the final symbol of a bend may be an end marker. Let $F$ be the set of single labels tagged $U,V$ and $D$ those tagged $X,Y$. The Boolean query $Q_2$ has one incoming atom $x_C\xrightarrow{C}z$ per entry of the following list, with a fresh variable $x_C$ for each entry and just the target $z$ shared:

$$B\cup F,\qquad B\cup D,\qquad B\cup\{e\in F\cup D:\text{the symbol of }e\ne q\}\quad(q\in I\cup L\cup\{o\}).$$

Each language in this list is written as a finite union of literal words. In $Q_1$ one or more choices from a finite union $A$ means $AA^*$.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Instances with nonempty words](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Language denoted by a regular expression](../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

None.

## Expansion

Keep the two kinds of end markers distinct. The bounds in $B$ concern what is skipped on the forward path: one domino word between consecutive indices, at most one index between consecutive letters. The two backward paths store the proposed common projections in reverse order.

## Sources

Defined here as a construction for the reduction.
