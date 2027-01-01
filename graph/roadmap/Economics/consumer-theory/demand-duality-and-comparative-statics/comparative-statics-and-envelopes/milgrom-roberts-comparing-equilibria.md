# Milgrom-Roberts comparing equilibria theorem

For a continuous self-map of a closed interval that shifts up with a parameter, the largest and smallest fixed points rise with the parameter, even when the map is not monotone in the state. Extremal equilibria thus have unambiguous comparative statics.

**Setting.** Let $a<b$, $T$ a poset and $f:[a,b]\times T\to[a,b]$ with $f(\cdot,t)$ continuous for each $t$ and $f(x,\cdot)$ nondecreasing for each $x$.

**Theorem (Milgrom and Roberts 1994).** For each $t$ the set of fixed points of $f(\cdot,t)$ is nonempty and compact, with greatest element $\bar x(t)$ and least element $\underline x(t)$, and for $t''\ge t'$

$$
\bar x(t'')\ge\bar x(t'),\qquad \underline x(t'')\ge\underline x(t').
$$

**Proof idea.** $h_t(x)=f(x,t)-x$ is continuous with $h_t(a)\ge 0\ge h_t(b)$, so fixed points exist and form a closed set. Since $h_{t''}(\bar x(t'))\ge h_{t'}(\bar x(t'))=0\ge h_{t''}(b)$, the intermediate value theorem gives a fixed point of $f(\cdot,t'')$ in $[\bar x(t'),b]$. Symmetrically, $h_{t'}(\underline x(t''))\le 0\le h_{t'}(a)$ gives a fixed point of $f(\cdot,t')$ in $[a,\underline x(t'')]$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Milgrom and Roberts (1994), Comparing equilibria, American Economic Review 84, 441–459.
- [Related record: Comparing Optima: Do Simplifying Assumptions Affect Conclusions?, Journal of Political Economy 102 (1994), 607–615 (a companion paper, not the equilibrium paper)](https://doi.org/10.1086/261948)
- [Villas-Boas (1997), Comparative Statics of Fixed Points, Journal of Economic Theory 73, 183–198 (extension to correspondences)](https://doi.org/10.1006/jeth.1996.2224)
