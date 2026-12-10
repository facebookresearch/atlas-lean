# Birth-size invariant density via division rate

This page concerns the chain of birth sizes and growth rates followed along one line of descent in a size-structured cell tree. It asks how the size marginal of an invariant law of this chain relates to the division rate $B$.

**Model.** Each cell $u$ of the binary genealogical tree $\mathcal{U} = \bigcup_{k \ge 0}\{0,1\}^k$ is born with size $\xi_u$ and an individual growth rate $\tau_u = v \in \mathcal{E}$, a compact subset of $(0,\infty)$. During its life its size grows exponentially, $\dot x = v x$, and it divides at size-dependent rate $B(x)$ into two daughters of half its size. Each daughter draws its growth rate from a Markov kernel $\rho(v,dv')$ given its mother's rate $v$. Assume $B$ is continuous, $B(0) = 0$ and $\int^\infty x^{-1}B(x)\,dx = \infty$, so every cell divides in finite time. Under these assumptions the piecewise deterministic Markov branching process is well defined, with almost surely no accumulation of division times.

**Notation.** Write $u^-$ for the parent of $u$ and $\boldsymbol{x} = (x,v)$ for a point of $\mathcal{S} = [0,\infty)\times\mathcal{E}$. The transition of (birth size, growth rate) from parent to child is
$$ \mathcal{P}_B(\boldsymbol{x},d\boldsymbol{x}') = \mathbb{P}\big((\xi_u,\tau_u)\in d\boldsymbol{x}' \,\big|\, (\xi_{u^-},\tau_{u^-}) = \boldsymbol{x}\big). $$
An invariant probability is a probability measure $\nu_B$ on $\mathcal{S}$ with $\nu_B\mathcal{P}_B = \nu_B$, where $\nu_B\mathcal{P}_B(d\boldsymbol{y}) = \int_{\mathcal{S}}\nu_B(d\boldsymbol{x})\,\mathcal{P}_B(\boldsymbol{x},d\boldsymbol{y})$. When $\nu_B(d\boldsymbol{x}) = \nu_B(x,dv)\,dx$, its size marginal is the density $\nu_B(y) = \int_{\mathcal{E}}\nu_B(y,dv)$. $\mathbb{E}_{\nu_B}$ is the expectation when the root $(\xi_\emptyset,\tau_\emptyset)$ has law $\nu_B$, and $\mathbf{1}_{A}$ is the indicator of the event $A$.

**Proposition.** Let $\mathcal{P}_B$ be the Markov chain of (birth size, growth rate) along a line of descent. If it has an invariant probability $\nu_B(x,dv)\,dx$ with size marginal $\nu_B(y)$, then
$$ \nu_B(y) = \frac{B(2y)}{y}\,\mathbb{E}_{\nu_B}\Big[\frac{1}{\tau_{u^-}}\mathbf{1}_{\{\xi_{u^-} \le 2y,\ \xi_u \ge y\}}\Big], $$
where $u^-$ is the parent of $u$. Hence $B$ can be read off from birth sizes and growth rates observed along the tree.

## Expansion

The representation of $\nu_B$ follows from the transition kernel of birth sizes. A cell born at size $\xi_{u^-}$ with rate $\tau_{u^-}$ divides at size $2y$ with density $\frac{B(2y)}{\tau_{u^-}2y}\exp\big(-\int_{\xi_{u^-}}^{2y}\frac{B(s)}{\tau_{u^-}s}ds\big)$. Integrating against $\nu_B$ and using invariance turns the survival factor into the indicator $\{\xi_{u^-} \le 2y,\ \xi_u \ge y\}$.

## Sources

- Marie Doumic, Marc Hoffmann, Nathalie Krell and Lydia Robert, "Statistical estimation of a growth-fragmentation model observed on a genealogical tree", arXiv:1210.3240 (2012), Section 3.2, Proposition 2, <https://doi.org/10.48550/arXiv.1210.3240>.
