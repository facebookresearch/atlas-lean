# Attribute values and intensities are unique up to scale

Let $\rho$ be a random choice rule on the finite subsets of a nonempty set $S$, with attribute systems, strong richness and complete attribute rules as on the page [Attribute rules, duplicates and strong richness](attribute-rules.md). Each attribute is identified with the set of objects that have it, so an attribute set is a set of nonempty subsets of $S$.

**Proposition.** Let $(w, \eta)$ with attribute set $Z$ and $(\hat w, \hat \eta)$ with attribute set $\hat Z$ be attribute systems, and let $\rho$ be a complete attribute rule that satisfies strong richness. Both systems represent $\rho$ if and only if $(w, \eta)$ represents $\rho$, $\hat Z = Z$, and there are $\alpha > 0$ and $\beta_x > 0$ for $x \in Z$ with $\hat w = \alpha w$ and $\hat \eta^x = \beta_x \eta^x$ for every $x \in Z$.

## Depends on

- [Attribute rules, duplicates and strong richness](attribute-rules.md)

## Proof depends on

None beyond the statement prerequisites for the "if" direction. With $\hat w = \alpha w$ and $\hat \eta^x = \beta_x \eta^x$, the sets $X(A)$ are unchanged, and in each term of the representing formula $\alpha$ cancels from $\hat w_x / \hat w(X(A))$ and $\beta_x$ cancels from $\hat \eta^x_s / \hat \eta^x(A)$, so $(\hat w, \hat \eta)$ represents the same rule as $(w, \eta)$. The source derives the "only if" direction from its proof of Theorem 2.

## Sources

- F. Gul, P. Natenzon and W. Pesendorfer, "Random choice as behavioral optimization", *Econometrica* 82(5) (2014), 1873–1912, <https://doi.org/10.3982/ECTA10621>, Section 3 (Proposition 1 and the remark after it), p. 1883, and the Appendix.
