# Tversky elimination by aspects

Elimination by aspects chooses by repeatedly drawing a desirable aspect with probability proportional to its weight and discarding alternatives that lack it; it is a random utility model that reduces to Luce's model without shared aspects.

**Setting.** $X$ is finite; each $x\in X$ has a nonempty finite aspect set $x'$ in a set $\mathfrak{A}$ with weights $w:\mathfrak{A}\to(0,\infty)$, and distinct alternatives have distinct aspect sets. For a menu $A$ with $|A|\ge2$, let $A^0=\bigcap_{y\in A}y'$ and $A_\alpha=\{y\in A:\alpha\in y'\}$.

**Theorem (Tversky 1972).** The recursion $P(x,\{x\})=1$ and, for $|A|\ge2$ and $x\in A$,

$$
P(x,A)=\frac{\sum_{\alpha\in x'\setminus A^0}w(\alpha)\,P(x,A_\alpha)}{\sum_{\beta\in\bigcup_{y\in A}y'\setminus A^0}w(\beta)}
$$

defines a random choice rule. It is regular and satisfies the Block–Marschak conditions

$$
\sum_{B:\,A\subseteq B\subseteq X}(-1)^{|B\setminus A|}P(x,B)\ge0\qquad(x\in A),
$$

so it is a random utility model. If the aspect sets are pairwise disjoint, $P(x,A)=v(x)/\sum_{y\in A}v(y)$ with $v(x)=\sum_{\alpha\in x'}w(\alpha)$.

## Depends on

- [Random choice rule](random-choice-rule.md)
- [Luce choice axiom and the ratio-scale representation](luce-choice-axiom-ratio-scale.md)

## Proof depends on

None.

## Expansion

- Distinct aspect sets make the denominator positive and each $A_\alpha$ a proper nonempty submenu, so the recursion terminates and probabilities sum to one by induction.
- Represent EBA as a random sequential elimination process and show the induced distribution over rankings generates $P$, which yields the Block–Marschak conditions and regularity.
- With disjoint aspect sets, $A^0=\emptyset$ and $A_\alpha=\{x\}$ for $\alpha\in x'$, giving the Luce form.

## Sources

- [Elimination by aspects: A theory of choice](https://doi.org/10.1037/h0032955) — Tversky, A. (1972), Psychological Review 79, 281–299.
