# Tag preservation for a four-rule inclusion-dependency chase

**Lemma (Amarilli et al., Appendix I, proof of Theorem 10, “From UCQ to CQ”).** Let $S$ be a binary relation symbol and let $R$ and $D$ be ternary relation symbols. Call the last argument of a fact over any of these relations its tag. Fix distinct constants $f$ and $t$, and let $F_f$ be a finite set of facts over $S$, $R$, and $D$ in which every tag is $f$. Consider the chase of $F_f$ using only the following inclusion dependencies, with all free variables universally quantified:

$$
\begin{aligned}
S(x,b)&\to\exists y\,R(x,y,b), & S(x,b)&\to\exists y\,D(x,y,b),\\
R(x,y,b)&\to S(y,b), & D(x,y,b)&\to S(y,b).
\end{aligned}
$$

Every fact added by this chase has tag $f$. If the resulting facts are united with a set $F_t$ of facts over the same relation symbols whose tags are all $t$, the $t$-tagged facts of the union are exactly $F_t$.

## Proof sketch

Each rule application reads the value of $b$ from the last argument of its body fact and copies it into the last argument of its head fact. A fresh witness for $y$ in either existential rule changes only the second argument of the new fact. Thus the first step, and each subsequent step, adds only facts with tag $f$. Taking the union of the stages of an infinite chase preserves this property.

## Depends on

- [Syntax of an inclusion dependency](../../dependencies-and-the-chase/ind.md)
- [The chase for inclusion dependencies](the-chase-for-inclusion-dependencies.md)

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", in *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 893–898, 2016. [arXiv:1607.00813v1](https://arxiv.org/pdf/1607.00813v1), Appendix I, proof of Theorem 10, “From UCQ to CQ,” displayed inclusion dependencies and the chase in the forward direction.
