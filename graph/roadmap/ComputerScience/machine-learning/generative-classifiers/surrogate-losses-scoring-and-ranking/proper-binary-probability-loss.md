# Proper and strictly proper losses for binary probability estimates

A binary probability loss is a binary loss $\ell$ whose prediction set is $[0,1]$: a report $t\in[0,1]$ estimates the probability $\eta$ of label $1$. Write $L$ for the conditional risk of $\ell$.

The loss is **proper** if, for every $\eta\in[0,1]$, the truthful report attains the conditional Bayes risk:

$$
L(\eta,\eta)=\underline L(\eta):=\inf_{t\in[0,1]} L(\eta,t).
$$

Equivalently, $L(\eta,\eta)\le L(\eta,t)$ for all $\eta,t\in[0,1]$. It is **strictly proper** if moreover the inequality is strict whenever $t\ne\eta$.

## Depends on

- [Conditional risk of a binary loss](conditional-risk-of-a-binary-loss.md)

## Proof depends on

None.

## Related topics

- [Is Proper](../../../../GameTheory/mechanism-design/proper-scoring-rules-quadratic-logarithmic-and-l/is-proper.md)
- [Is Strictly Proper](../../../../GameTheory/mechanism-design/proper-scoring-rules-quadratic-logarithmic-and-l/is-strictly-proper.md)
- [Convex representation of proper scoring rules (negated losses)](../../../../GameTheory/mechanism-design/proper-scoring-rules/is-proper-iff-exists-convex-on-subgradie-2.md)
- [Optimal conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/opt-risk.md)

## Sources

- M. D. Reid and R. C. Williamson, [*Composite Binary Losses*](https://jmlr.org/papers/volume11/reid10a/reid10a.pdf), Journal of Machine Learning Research 11 (2010), §2.1 and §3.1, pp. 2390–2391 (Bayes risk, properness and uniqueness).
