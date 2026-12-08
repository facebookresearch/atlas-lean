# Three-variable modal encoding of a Post correspondence instance

Write $P=((x_i,y_i))_{i=1}^n$ for a nonempty list of pairs of words coded as positive base-$s$ numerals, $s\ge2$. Use their ordinary positional digits (no leading zero), let $\lVert t\rVert_s$ be the length of the digit word for $t$, and let $a\smallfrown b$ denote digit-word concatenation encoded by $a s^{\lVert b\rVert_s}+b$. A solution is a nonempty sequence of tile indices whose two concatenations agree.

Use distinct propositional variables $x,y,z$, separate from the numerical tile entries $x_i,y_i$. The finite set $\Gamma_P$ consists of the following formulas:

1. $\neg\square 0\to(\square p\leftrightarrow\lozenge p)$ for each $p\in\{x,y,z\}$;
2. $\neg\square 0\to(z\leftrightarrow\square z)$;
3. the single disjunction below.

$$
\bigvee_{i=1}^{n}\left((x\leftrightarrow((\square x)^{s^{\lVert x_i\rVert_s}}z^{x_i}))\wedge(y\leftrightarrow((\square y)^{s^{\lVert y_i\rVert_s}}z^{y_i}))\right).
$$

The conclusion formula is $\varphi_P=(x\leftrightarrow y)^2\to((x\to xz)\vee z)$. All formula powers are products, with power zero denoting $1$; the powers of the integer base $s$ are natural-number exponents indexing those products.

## Depends on

- [Many-valued modal formula](modal-formula.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Base-$k$ expansion](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/base-digits.md)

## Proof depends on

None.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §2, Definition 2.7 and the preceding paragraph (p. 1585); §3, formulas (1)–(3) and the definition of $\varphi_P$ after Theorem 3.2 (p. 1586).
