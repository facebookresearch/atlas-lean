# Manzini–Mariotti categorize then choose

Categorize-then-choose eliminates alternatives belonging to categories dominated by other categories present in the menu and then picks the best survivor; such choice is characterized by Weak WARP alone.

**Setting.** $X$ is finite and $c$ selects $c(S)\in S$ for every nonempty $S\subseteq X$. A shading relation is an asymmetric relation $\triangleright$ on nonempty subsets (categories) of $X$. Given $S$, $x\in S$ is shaded if there are categories $R,R'\subseteq S$ with $x\in R$ and $R'\triangleright R$; let $\Sigma(S)$ be the unshaded elements. Weak WARP: if $x\ne y$, $\{x,y\}\subseteq S\subseteq T$ and $x=c(\{x,y\})=c(T)$, then $y\ne c(S)$.

**Theorem (Manzini and Mariotti 2012).** $c$ is a categorize-then-choose rule, i.e. there are a shading relation $\triangleright$ and a complete asymmetric preference $\succ$ (every two distinct alternatives are compared) with

$$
\{c(S)\}=\{x\in\Sigma(S):\ \nexists y\in\Sigma(S),\ y\succ x\}\quad\text{for all nonempty }S,
$$

if and only if $c$ satisfies Weak WARP. In particular every rational shortlist method is a categorize-then-choose rule.

## Depends on

- [Manzini–Mariotti sequentially rationalizable choice](manzini-mariotti-rational-shortlist.md)

## Proof depends on

None.

## Expansion

- Necessity: if $x$ beats $y$ in the pair and survives in $T$, any category shading $y$ in an intermediate $S$ cannot make $y$ the final choice there without contradicting the pairwise comparison.
- Sufficiency: let $\succ$ be binary choice, and let a menu $S$ shade the singleton $\{y\}$, that is $S\triangleright\{y\}$, when $y\in S$ beats $c(S)$ in the pair $\{y,c(S)\}$. Weak WARP keeps $c(T)$ unshaded in every larger menu $T$, and every survivor there other than $c(T)$ loses to $c(T)$.
- The last claim follows since rational shortlist methods satisfy Weak WARP.

## Sources

- [Categorize Then Choose: Boundedly Rational Choice and Welfare](https://doi.org/10.1111/j.1542-4774.2012.01078.x) — Manzini, P. and Mariotti, M. (2012), Journal of the European Economic Association 10, 1141–1165.
