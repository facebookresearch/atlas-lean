# Probability formula for eliminating a separator variable

Let $Q=\exists z\,B$ be a Boolean positive existential query expression with separator variable $z$. Let $\mathcal D$ be a finite tuple-independent probabilistic database for its vocabulary, and let $A$ be the set of constants occurring in its underlying instance. Use $A$ as the range of existential quantification in each possible world. For $a\in A$, let $B[a/z]$ replace the free occurrences of $z$ in $B$ by $a$, and write $p_{\mathcal D}(F)$ for the probability that a world satisfies $F$. The events that $B[a/z]$ holds, indexed by $a\in A$, are mutually independent. Consequently,

$$
p_{\mathcal D}(Q)=1-\prod_{a\in A}\bigl(1-p_{\mathcal D}(B[a/z])\bigr).
$$

The product over an empty active domain is $1$.

## Depends on

- [Separator variables for Boolean queries](separator-variables.md)
- [Tuple-independent probabilistic databases and query probability](tuple-independent-probabilistic-databases.md)

## Proof depends on

None.

## Sources

- N. Dalvi and D. Suciu, "The dichotomy of probabilistic inference for unions of conjunctive queries", Journal of the ACM 59(6), Article 30 (2012), authors' copy https://homes.cs.washington.edu/~suciu/jacm-dichotomy.pdf, Section 3, Proposition 3.3, equation (8).
