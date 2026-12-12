# Gilboa–Schmeidler updating ambiguous beliefs

For maxmin preferences whose priors form the core of a belief function, Dempster–Shafer updating coincides with maximum-likelihood updating of the priors, and both follow from a pessimistic rule for conditional preferences.

**Setting.** Let $S$ be a finite state space and $\nu$ a belief function, that is, a totally monotone capacity on $2^{S}$; its core $\mathcal{C}(\nu)=\{P:P(A)\ge\nu(A)\text{ for all }A\}$ is nonempty and $\int\varphi\,d\nu=\min_{P\in\mathcal{C}(\nu)}\mathbb{E}_P\varphi$. Let $B\subseteq S$ with $\nu(B^{c})<1$. The Dempster–Shafer update is, for $A\subseteq S$,

$$
\nu_B(A)=\frac{\nu((A\cap B)\cup B^{c})-\nu(B^{c})}{1-\nu(B^{c})}.
$$

Maximum-likelihood updating keeps the priors maximizing the probability of $B$ and conditions them: $\mathcal{C}_B=\{P(\cdot\mid B):P\in\mathcal{C}(\nu),\ P(B)=\max_{Q\in\mathcal{C}(\nu)}Q(B)\}$.

**Theorem (Gilboa and Schmeidler 1993).** The set $\mathcal{C}_B$ equals the core of $\nu_B$, so maxmin expected utility over $\mathcal{C}_B$ equals Choquet expected utility with respect to $\nu_B$. This conditional preference is the one obtained from the unconditional preference by the pessimistic rule that compares acts $f,g$ on $B$ after setting both equal to a best outcome on $B^{c}$.

## Expansion

- Note $\max_{Q\in\mathcal{C}(\nu)}Q(B)=1-\nu(B^{c})>0$.
- Show each likelihood-maximizing prior conditioned on $B$ dominates $\nu_B$, so $\mathcal{C}_B\subseteq\mathcal{C}(\nu_B)$.
- Use the Möbius masses of $\nu$ to construct, for each element of the core of $\nu_B$, a likelihood-maximizing prior inducing it.
- Compute the Choquet value of an act set to a best outcome off $B$ to obtain the pessimistic rule.

## Depends on

- [Schmeidler integral representation without additivity](schmeidler-integral-representation.md)

## Proof depends on

- [Schmeidler integral representation without additivity](schmeidler-integral-representation.md)

## Sources

- [Gilboa and Schmeidler (1993), Updating Ambiguous Beliefs, Journal of Economic Theory 59](https://doi.org/10.1006/jeth.1993.1003)
