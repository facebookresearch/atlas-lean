# Every Luce rule is an attribute rule

Let $\rho$ be a random choice rule on the finite subsets of a nonempty set $S$, with Luce rules as on the page [Under richness, independence characterizes the Luce rule](../luce-rule-and-stochastic-preference/luce-rule-characterization-by-independence.md) and attribute rules as on the page [Attribute rules, duplicates and strong richness](attribute-rules.md).

**Proposition.** If $\rho$ is the Luce rule of a value $v : S \to (0, \infty)$, then $\rho$ is represented by the attribute system with attribute set $Z = S$, attribute value $w_x = v(x)$, and simple intensity $\eta^x_s = 1$ if $x = s$ and $0$ otherwise.

## Depends on

- [Under richness, independence characterizes the Luce rule](../luce-rule-and-stochastic-preference/luce-rule-characterization-by-independence.md)
- [Attribute rules, duplicates and strong richness](attribute-rules.md)

## Proof depends on

None beyond the statement prerequisites. Each $X_s = \{s\}$ is nonempty and finite, and distinct attributes $x \ne y$ are had by the distinct sets $\{x\}$ and $\{y\}$, so $(w, \eta)$ is an attribute system. For $s \in A \in \mathcal A_+$, $X(A) = A$ and $\eta^x(A) = 1$ for $x \in A$, so the representing formula gives

$$\sum_{x \in A} \frac{v(x)}{v(A)} \eta^x_s = \frac{v(s)}{v(A)} = \rho_s(A).$$

## Sources

- F. Gul, P. Natenzon and W. Pesendorfer, "Random choice as behavioral optimization", *Econometrica* 82(5) (2014), 1873–1912, <https://doi.org/10.3982/ECTA10621>, Section 3 (the remark after Example 6 that every Luce rule is an attribute rule), p. 1881.
