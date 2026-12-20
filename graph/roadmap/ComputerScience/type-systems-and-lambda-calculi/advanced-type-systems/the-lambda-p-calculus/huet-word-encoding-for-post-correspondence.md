# Huet's word encoding detects Post correspondence

Let a well-formed λP context contain distinct declarations $T:\mathit{Type}$, $a,b:T\to T$, and $c:T$, where grouped declarations abbreviate consecutive entries. For every finite word $w$ over $\{A,B\}$, define the term $\widehat w:T\to T$ by recursion. With $\varepsilon$ the empty word and $Aw$ and $Bw$ denoting prefixing a letter, put

$$
\widehat\varepsilon=\lambda y:T.\,y,\qquad
\widehat{Aw}=\lambda y:T.\,a\,(\widehat w\,y),\qquad
\widehat{Bw}=\lambda y:T.\,b\,(\widehat w\,y).
$$

Write $\widetilde w=|\widehat w|$ for the pure term obtained by erasing every binder annotation. Induction on $w$ gives the displayed type of its encoding.

**Lemma.** Given $n\ge 1$ pairs $(\varphi_i,\psi_i)_{i=1}^n$ of finite binary words, allowing empty words, let $i_1,\ldots,i_p$ be any sequence of indices in $\{1,\ldots,n\}$ with $p\ge 1$. It is a Post correspondence solution, meaning $\varphi_{i_1}\cdots\varphi_{i_p}=\psi_{i_1}\cdots\psi_{i_p}$, if and only if

$$
\widehat\varphi_{i_1}\,(\cdots(\widehat\varphi_{i_p}\,c)\cdots)
\equiv_\beta
\widehat\psi_{i_1}\,(\cdots(\widehat\psi_{i_p}\,c)\cdots),
$$

where $\equiv_\beta$ denotes β-convertibility.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [β-reduction](../../untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof

Applying $\widehat w$ to an argument replaces each letter, from left to right, by one enclosing application of $a$ or $b$. This follows by induction on $w$: the empty encoding returns the argument, and a leading letter contributes exactly one outer application. Thus nesting the encoded functions on $c$ yields the application chain for the concatenated word, ending in $c$. Each chain is β-normal. Since $a$, $b$, and $c$ are distinct variables, its syntax determines the word, including the empty word represented by $c$ alone. Confluence identifies β-convertibility of the two sides with equality of these normal forms.

## Sources

- Gilles Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, <https://doi.org/10.1007/BFb0037103>. In the [author's version](https://arxiv.org/pdf/2306.07599v1), §4, p. 4, Definition 5 attributes the encoding to Huet and Proposition 3 gives the equivalence; §1, p. 3 gives the normal-form criterion for conversion.
