# Blame safety of the cast operations in $\lambda^{B\prime}$

Both variants of $\lambda^{B\prime}$ satisfy the following blame-safety conditions. Let $p$ be any label and let $c$ be a cast from $A$ to $B$ that is safe for $p$.

- If $c$ is a cross cast, both component casts are safe for $p$, including the reversed domain cast in the arrow case.
- If $c$ is active and $V : \Gamma \vdash A$ is a value safe for $p$ in any context $\Gamma$, then the term $\mathrm{applyCast}(V,c) : \Gamma \vdash B$ is safe for $p$.

## Depends on

- [The ground-cast calculus $\lambda^{B\prime}$ with explicit wrappers](ground-casts-with-explicit-wrappers.md)
- [Safety for a blame label in $\lambda^{B\prime}$](safe-labels-in-the-ground-cast-calculus.md)

## Proof depends on

None.

## Sources

- J. G. Siek and T. Chen, [*Parameterized cast calculi and reusable meta-theory for gradually typed lambda calculi*](https://doi.org/10.1017/S0956796821000241), *Journal of Functional Programming* 31 (2021), e30, §3.10 (Figure 11 and the active-cast condition on p. 22), §5.3.2 (application of Lemma 30, Propositions 55 and 57 and Lemma 56, pp. 38–39). The article states this for its printed presentation, whose variant 2 rules for active product and sum casts differ from release v2.1 (see the Remarks on the calculus page).
- Agda proof accompanying the paper (p. 4), v2.1: [GroundInertXBlame](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/GroundInertXBlame.agda#L37-L130) and [GroundCastBlame](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/GroundCastBlame.agda#L37-L153), the six component operations and `applyCast-pres-allsafe`, the proof for the `applyCast` of release v2.1 stated here.
