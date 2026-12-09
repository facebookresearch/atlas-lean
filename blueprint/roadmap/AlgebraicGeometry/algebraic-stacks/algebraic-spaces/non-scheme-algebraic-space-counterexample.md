# Non-scheme algebraic space from an étale Galois quotient

Glueing a quadratic Galois cover $\mathbb{A}^1_{k'} \to \mathbb{A}^1_k$ along the Galois involution away from the origin defines an étale equivalence relation whose quotient algebraic space $X = U/R$ is quasi-compact, locally separated, and étale over $\mathbb{A}^1_k$, yet is not a scheme.

Let $k$ be a field and let $k'/k$ be a separable quadratic field extension with Galois group $\operatorname{Gal}(k'/k) = \{1, \sigma\}$. Set $S = \operatorname{Spec}(k[x]) = \mathbb{A}^1_k$ and $U = \operatorname{Spec}(k'[x]) = \mathbb{A}^1_{k'}$, with origin $0_U \in U$ cut out by $x = 0$. Then

$$U \times_S U = \operatorname{Spec}\bigl((k' \otimes_k k')[x]\bigr) = \Delta(U) \amalg \Delta'(U),$$

where $\Delta' = (1, \sigma) \colon U \to U \times_S U$. Define the open subscheme

$$R = \Delta(U) \amalg \Delta'(U \setminus \{0_U\}) \subset U \times_S U.$$

**Theorem (Non-scheme algebraic space).** The morphism $j \colon R \to U \times_S U$ is an étale equivalence relation on $U$ over $S$, so the quotient $X = U/R$ is an algebraic space over $S$ with the following properties:

1. the induced morphism $X \to S$ is étale, restricts to an isomorphism over $S \setminus \{0_S\}$, and has fiber $0_X \cong \operatorname{Spec}(k')$ over $0_S$;
2. $X$ is quasi-compact, quasi-separated, and locally separated, yet not separated over $S$; and
3. $X$ is **not a scheme**: if $X$ were a scheme, then its local ring $\mathcal{O}_{X, 0_X}$ at $0_X$ would be a local domain with fraction field $k(x)$ containing $k[x]_{(x)}$ with $x \in \mathfrak{m}_{0_X}$ (dominating the discrete valuation ring $k[x]_{(x)}$) and having residue field $k'$. Because a discrete valuation ring is maximal for domination among local subrings of its fraction field, this forces $\mathcal{O}_{X, 0_X} = k[x]_{(x)}$, contradicting $\kappa(\mathcal{O}_{X, 0_X}) = k' \supsetneq k$.

## Depends on

- [Quotient of an étale equivalence relation is an algebraic space](quotient-of-an-etale-equivalence-relation-is-an-algebraic-space.md)
- [Separated locally quasi-finite morphisms of algebraic spaces are representable](separated-locally-quasi-finite-morphisms-are-representable.md)

## Proof depends on

- [Quotient of an étale equivalence relation is an algebraic space](quotient-of-an-etale-equivalence-relation-is-an-algebraic-space.md)
- [Étale equivalence relation presentation of an algebraic space](etale-equivalence-relation-presentation-of-an-algebraic-space.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Example ([Tag 03FN](https://stacks.math.columbia.edu/tag/03FN)).
- D. Knutson, [*Algebraic Spaces*](https://doi.org/10.1007/BFb0059750), Lecture Notes in Math. 203, Springer, 1971, Ch. I, Example 1.
