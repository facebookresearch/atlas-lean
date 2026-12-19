# A product-preserving injection from pairs of words to regular languages

Each pair of words from disjoint binary alphabets determines a regular language over their union. This assignment is effective and injective and preserves products, but not the identity.

Let $A=\{a,b\}$, $B=\{c,d\}$ and $\Gamma=A\cup B$. Write $\operatorname{sw}(w)$ for the scattered subwords of $w$, obtained by retaining any subsequence of its positions, including none. Let $X$ be the set of words in $\Gamma^*$ containing a letter of each alphabet. For $u\in A^*$ and $t\in B^*$ put

$$
L(u,t)=\operatorname{sw}(u)\cup\operatorname{sw}(t)\cup X.
$$

One can compute a regular expression for $L(u,t)$ from $(u,t)$. The map is injective and satisfies $L(u,t)L(v,s)=L(uv,ts)$ for all $(u,t),(v,s)\in A^*\times B^*$, with componentwise concatenation in the source and language concatenation in the target. In contrast, $L(\varepsilon,\varepsilon)=\{\varepsilon\}\cup X\ne\{\varepsilon\}$.

## Depends on

- [Language denoted by a regular expression](../../../TheoryOfComputation/regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

None.

## Proof

For a word $w=w_1\cdots w_n$, concatenate the expressions that choose either $\varepsilon$ or $w_i$ at each position. This denotes $\operatorname{sw}(w)$. For $X$, take the union of the expressions $\Gamma^* A\Gamma^* B\Gamma^*$ and $\Gamma^* B\Gamma^* A\Gamma^*$, using $A$ and $B$ for the languages of their individual letters. These give the expression for $L(u,t)$ by union.

The product $L(u,t)L(v,s)$ contains all of $X$, since $X$ is in the first factor and $\varepsilon$ is in the second. To obtain an $A$-only word, both factors must be $A$-only, so that part of the product is $\operatorname{sw}(u)\operatorname{sw}(v)=\operatorname{sw}(uv)$: a subsequence of $uv$ splits at the boundary between $u$ and $v$. The $B$-only part is $\operatorname{sw}(ts)$ for the same reason. These parts and $X$ cover the product. Finally $u$ and $t$ are recovered as the unique longest $A$-only and $B$-only words of $L(u,t)$, respectively.

## Sources

- Juhani Karhumäki and Aleksi Saarela, "The unique decipherability in the monoid of regular languages is undecidable", *Fundamenta Informaticae* 110(1–4):197–200, 2011, doi:[10.3233/FI-2011-537](https://doi.org/10.3233/FI-2011-537); [author copy](https://amsaar.gitlab.io/articles/kasa11ibarra.pdf), pp. 2–3, equation (1) and Lemma 2.2. The lemma's morphism preserves products, not the monoid unit.
