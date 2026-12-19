# Fudenberg–Iijima–Strzalecki revealed perturbed utility

A full-support random choice rule is an additive perturbed utility rule exactly when it satisfies an acyclicity condition, a cardinal strengthening of ordinal independence of irrelevant alternatives; such rules are regular and include logit.

**Setting.** $X$ is finite and $\rho$ is a random choice rule on all nonempty menus with $\rho(x,A)>0$ for $x\in A$. Acyclicity: for every $n\ge1$, bijections $\sigma,\tau$ of $\{1,\dots,n\}$ and pairs $(x_i,A_i)$ with $x_i\in A_i$ and $x_{\sigma(i)}\in A_{\tau(i)}$, if $\rho(x_i,A_i)\ge\rho(x_{\sigma(i)},A_{\tau(i)})$ for every $i$, then equality holds for every $i$.

**Theorem (Fudenberg, Iijima and Strzalecki 2015).** $\rho$ has an additive perturbed utility representation if and only if it satisfies acyclicity. Every APU rule satisfies ordinal IIA, i.e. for $x,y\in A\cap B$,

$$
\rho(x,A)\ge\rho(y,A)\iff\rho(x,B)\ge\rho(y,B),
$$

and regularity; the cost $c(q)=\eta q\ln q$ gives the Luce (logit) rule.

## Depends on

- [Additive perturbed utility](additive-perturbed-utility.md)
- [Luce choice axiom and the ratio-scale representation](luce-choice-axiom-ratio-scale.md)

## Proof depends on

None.

## Expansion

- Necessity: from $u(x)-c'(\rho(x,A))=\lambda_A$, summing over the two permuted families gives equal totals of $c'$ values, which strict monotonicity of $c'$ makes incompatible with all inequalities weak and at least one strict.
- Sufficiency: acyclicity is a cancellation condition that yields, by a theorem of the alternative, an increasing function $f$ on $(0,1]$ and values $u,\lambda$ with $f(\rho(x,A))=u(x)-\lambda_A$.
- Integrate $f$ to obtain a strictly convex steep cost $c$ and verify the first-order conditions.
- Regularity: adding an item raises $\lambda_A$, lowering every existing probability.

## Sources

- [Stochastic Choice and Revealed Perturbed Utility](https://doi.org/10.3982/ecta12660) — Fudenberg, D., Iijima, R. and Strzalecki, T. (2015), Econometrica 83, 2371–2409.
