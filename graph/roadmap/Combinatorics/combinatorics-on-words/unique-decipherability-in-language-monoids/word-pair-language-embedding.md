# The word-pair map is injective and preserves products

Let $A=\{a,b\}$ and $B=\{c,d\}$ be disjoint and write $L(u,t)$ for the language consisting of the scattered subwords of either coordinate and all words over $A\cup B$ using both alphabets. The product of languages is $KL=\{xy:x\in K,\ y\in L\}$.

The map $(u,t)\mapsto L(u,t)$ is an injective semigroup morphism. Explicitly, for all $u,v\in A^*$ and $t,s\in B^*$, with empty words allowed,

$$
L(u,t)L(v,s)=L(uv,ts),\qquad
L(u,t)=L(v,s)\ \Longrightarrow\ u=v\ \text{and}\ t=s.
$$

Preservation of the identity is not part of the assertion.

## Depends on

- [The language of a word pair](word-pair-language.md)

## Proof depends on

None.

## Sources

- Juhani Karhumäki and Aleksi Saarela, [*The Unique Decipherability in the Monoid of Regular Languages is Undecidable*](https://amsaar.gitlab.io/articles/kasa11ibarra.pdf), *Fundamenta Informaticae* 110 (2011), §2, Lemma 2.2 and its proof.
