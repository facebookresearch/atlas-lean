# Manzini–Mariotti stochastic consideration sets

When each alternative is noticed independently with its own probability and the best noticed one is chosen, choice probabilities take a product form; two axioms on deleting alternatives characterize the model and identify its parameters.

**Setting.** $X$ is finite and $a^*\notin X$ is a default chosen when nothing is noticed. For each $A\subseteq X$ (possibly empty), $\rho(\cdot,A)$ is a probability on $A\cup\{a^*\}$ with $0<\rho(a,A)<1$ for $a\in A$ and $\rho(a^*,A)>0$.

**Axioms.** i-Asymmetry: for distinct $a,b\in A$, if $\rho(a,A\setminus\{b\})\ne\rho(a,A)$ then $\rho(b,A\setminus\{a\})=\rho(b,A)$. i-Independence: for $b\in A\cap B$ and $a\in(A\cap B)\cup\{a^*\}$ with $a\ne b$,

$$
\frac{\rho(a,A\setminus\{b\})}{\rho(a,A)}=\frac{\rho(a,B\setminus\{b\})}{\rho(a,B)} .
$$

**Theorem (Manzini and Mariotti 2014).** $\rho$ satisfies i-Asymmetry and i-Independence if and only if there are a strict linear order $\succ$ on $X$ and $\gamma:X\to(0,1)$ with

$$
\rho(a,A)=\gamma(a)\prod_{b\in A:\,b\succ a}\bigl(1-\gamma(b)\bigr)\quad(a\in A),\qquad \rho(a^*,A)=\prod_{b\in A}\bigl(1-\gamma(b)\bigr).
$$

The pair $(\succ,\gamma)$ is unique: $\gamma(a)=\rho(a,\{a\})$ and $b\succ a$ iff $\rho(a,\{a,b\})<\rho(a,\{a\})$.

## Depends on

- [Random choice rule](random-choice-rule.md)

## Proof depends on

None.

## Expansion

- Necessity: deleting $b\succ a$ multiplies $\rho(a,\cdot)$ by $1/(1-\gamma(b))$ in every menu; deleting $b\prec a$ leaves it unchanged.
- Sufficiency: define $\gamma$ from singletons and $\succ$ from the effect of deletions; i-Asymmetry makes $\succ$ asymmetric and i-Independence makes deletion ratios menu independent.
- Induct on menu size to obtain the product formula; uniqueness follows from the identification formulas.

## Sources

- Manzini, P. and Mariotti, M. (2014), Stochastic choice and consideration sets, Econometrica 82. Working-paper version: [Stochastic Choice and Consideration Sets (SSRN, 2012)](https://doi.org/10.2139/ssrn.2164634).
