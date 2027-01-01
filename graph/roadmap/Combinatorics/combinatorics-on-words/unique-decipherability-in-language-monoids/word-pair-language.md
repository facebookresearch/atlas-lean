# The language of a word pair

Fix disjoint alphabets $A=\{a,b\}$ and $B=\{c,d\}$ and put $\Gamma=A\cup B$. Write $\operatorname{sw}(w)$ for all words obtained by retaining any strictly increasing sequence of positions in the word $w$. The positions need not be consecutive. Retaining none gives the empty word $\varepsilon$; retaining all gives $w$.

Let $X$ consist of the words in $\Gamma^*$ containing at least one letter of $A$ and at least one letter of $B$, in either order. For $u\in A^*$ and $t\in B^*$, including empty words, define the language over $\Gamma$ by

$$
L(u,t)=\operatorname{sw}(u)\cup\operatorname{sw}(t)\cup X.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Juhani Karhumäki and Aleksi Saarela, [*The Unique Decipherability in the Monoid of Regular Languages is Undecidable*](https://amsaar.gitlab.io/articles/kasa11ibarra.pdf), *Fundamenta Informaticae* 110 (2011), §2, equation (1) and the definitions immediately before it.
