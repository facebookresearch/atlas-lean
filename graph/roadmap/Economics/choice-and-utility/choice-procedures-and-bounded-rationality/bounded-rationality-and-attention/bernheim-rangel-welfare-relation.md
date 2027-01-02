# Bernheim–Rangel acyclic behavioral welfare relation

Bernheim and Rangel's unambiguous choice relation ranks $x$ above $y$ when $y$ is never chosen while $x$ is available; it is always acyclic, so welfare optima exist, and it reduces to revealed preference for rational choice.

**Setting.** $X$ is a set of alternatives. A generalized choice situation is $G=(A,d)$ with $A\subseteq X$ nonempty and $d$ an ancillary condition; $\mathcal{G}$ is a domain such that for every finite nonempty $A$ some $(A,d)\in\mathcal{G}$. A choice correspondence gives nonempty $C(G)\subseteq A$. Define $xP^*y$ iff $y\notin C(A,d)$ for every $(A,d)\in\mathcal{G}$ with $x,y\in A$.

**Theorem (Bernheim and Rangel 2009).**

- $P^*$ is acyclic.
- For every $(A,d)\in\mathcal{G}$, no element of $C(A,d)$ is $P^*$-dominated within $A$; in particular, every finite nonempty $A$ has a $P^*$-maximal element.
- If $C(A,d)=\{x\in A: xRy\ \forall y\in A\}$ for a complete transitive $R$, independent of $d$, then $xP^*y$ iff $xRy$ and not $yRx$.

**Proof.** If $x_1P^*x_2\cdots P^*x_kP^*x_1$, take $(A,d)$ with $A=\{x_1,\dots,x_k\}$ and $x_i\in C(A,d)$; then $x_{i-1}P^*x_i$ (indices mod $k$) is contradicted. The second item is immediate from the definition. For the third, $y$ is never chosen when $x$ is available iff $y$ is never $R$-maximal in such a menu, iff $x$ is strictly preferred to $y$, using the menu $\{x,y\}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Beyond Revealed Preference: Choice-Theoretic Foundations for Behavioral Welfare Economics](https://doi.org/10.1162/qjec.2009.124.1.51) — Bernheim, B. D. and Rangel, A. (2009), Quarterly Journal of Economics 124, 51–104.
