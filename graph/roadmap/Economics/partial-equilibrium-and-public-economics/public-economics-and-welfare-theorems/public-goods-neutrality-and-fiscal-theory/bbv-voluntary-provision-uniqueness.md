# Bergstrom-Blume-Varian existence and uniqueness of voluntary provision

When both the private and the public good are strictly normal, the voluntary-contribution game has exactly one Nash equilibrium, and the total supply, every contribution and the set of contributors are pinned down by a single monotone equation.

**Setting.** Use the voluntary-contribution economy with incomes $w_i>0$, demands $f_i$ out of full income and $\varphi_i(G)=f_i^{-1}(G)-G$, under the strict normality assumptions stated there.

**Theorem (Bergstrom, Blume and Varian 1986).** Let

$$
\Psi(G)=\sum_{i=1}^n\max\{0,\,w_i-\varphi_i(G)\}-G,\qquad G\ge0 .
$$

Then $\Psi$ is continuous and strictly decreasing with $\Psi(0)>0$, so it has a unique zero $G^*>0$. The contribution profile

$$
g_i^*=\max\{0,\,w_i-\varphi_i(G^*)\}\qquad(i=1,\dots,n)
$$

is a Nash equilibrium, and it is the only one. In particular the equilibrium supply $G^*$ and the contributor set $C=\{i:w_i>\varphi_i(G^*)\}$ are unique, and $C$ is nonempty.

## Expansion

- Show that, by strict quasiconcavity, $g_i$ is a best response to $G_{-i}$ iff $G=\max\{f_i(w_i+G_{-i}),G_{-i}\}$.
- Rewrite this as $g_i=\max\{0,w_i-\varphi_i(G)\}$ in terms of the total $G$, using that $f_i$ is strictly increasing.
- Use that each $\varphi_i$ is continuous, strictly increasing and vanishes at $0$ to get the properties of $\Psi$.
- Conclude existence and uniqueness from the intermediate value theorem and strict monotonicity, and recover each $g_i$ from $G^*$.

## Depends on

- [Voluntary-contribution economy with a pure public good](voluntary-public-good-provision-economy.md)

## Proof depends on

- [Voluntary-contribution economy with a pure public good](voluntary-public-good-provision-economy.md)

## Sources

- Bergstrom, Blume and Varian (1986), On the private provision of public goods, Journal of Public Economics: [doi:10.1016/0047-2727(86)90024-1](https://doi.org/10.1016/0047-2727(86)90024-1)
