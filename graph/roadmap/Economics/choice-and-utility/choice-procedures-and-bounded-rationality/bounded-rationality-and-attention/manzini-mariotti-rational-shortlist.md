# Manzini–Mariotti sequentially rationalizable choice

A rational shortlist method first discards alternatives dominated under one relation and then picks the best survivor under a second; such choice is characterized by Expansion and a weakened WARP.

**Setting.** $X$ is finite and $c$ selects $c(S)\in S$ for every nonempty $S\subseteq X$. For an asymmetric relation $Q$ let $\max(S;Q)=\{x\in S:\ \nexists y\in S,\ yQx\}$.

**Definition.** $c$ is a rational shortlist method (RSM) if there are asymmetric relations $P_1,P_2$ on $X$ with

$$
\{c(S)\}=\max\bigl(\max(S;P_1);P_2\bigr)\quad\text{for all nonempty }S\subseteq X .
$$

**Axioms.** Expansion: if $x=c(S)=c(T)$ then $x=c(S\cup T)$. Weak WARP: if $\{x,y\}\subseteq S\subseteq T$ and $x=c(\{x,y\})=c(T)$, then $y\ne c(S)$.

**Theorem (Manzini and Mariotti 2007).** $c$ is an RSM if and only if it satisfies Expansion and Weak WARP.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Necessity: an alternative chosen from two menus survives both rounds in their union; and if $x$ beats $y$ in the pair and is chosen from $T$, then $y$ cannot be the final survivor in an intermediate $S$.
- Sufficiency: define $P_2$ from binary choices and $P_1$ by $xP_1y$ when $y$ is never chosen from a menu containing $x$ where binary choice would favour $y$.
- Verify, using Expansion and Weak WARP, that the two-stage elimination always leaves exactly $c(S)$.

## Sources

- [Sequentially Rationalizable Choice](https://doi.org/10.1257/aer.97.5.1824) — Manzini, P. and Mariotti, M. (2007), American Economic Review 97, 1824–1839.
