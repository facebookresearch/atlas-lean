# Replica exchange economy

The r-fold replica of an exchange economy contains r identical copies of each consumer type, the standard device for making an economy large while holding the distribution of tastes and endowments fixed.

**Setting.** A base exchange economy has $\ell$ commodities and $m$ consumer types $t=1,\dots,m$. Type $t$ has consumption set $\mathbb{R}^{\ell}_{+}$, a complete, transitive, continuous preference $\succsim_t$ with strict part $\succ_t$, and endowment $\omega_t\in\mathbb{R}^{\ell}_{+}$, with $\sum_t\omega_t\gg 0$.

**Definition (Replica economy).** For an integer $r\ge 1$, the economy $\mathcal{E}_r$ has consumers $(t,q)$ with $t\in\{1,\dots,m\}$ and $q\in\{1,\dots,r\}$, where consumer $(t,q)$ has preference $\succsim_t$ and endowment $\omega_t$. An allocation $x=(x_{tq})$ with $x_{tq}\in\mathbb{R}^{\ell}_{+}$ is feasible if

$$
\sum_{t=1}^{m}\sum_{q=1}^{r}x_{tq}=r\sum_{t=1}^{m}\omega_t .
$$

**Definition (Core of a replica).** A nonempty coalition $S$ of consumers blocks $x$ if there are bundles $y_{tq}\in\mathbb{R}^{\ell}_{+}$ for $(t,q)\in S$ with $\sum_{(t,q)\in S}y_{tq}=\sum_{(t,q)\in S}\omega_t$ and $y_{tq}\succ_t x_{tq}$ for all $(t,q)\in S$. The core $C(\mathcal{E}_r)$ is the set of feasible allocations blocked by no coalition.

If preferences are strictly convex and monotone, every core allocation of $\mathcal{E}_r$ gives the same bundle to all consumers of a type (equal treatment). The core is then identified with a set $C_r\subseteq\mathbb{R}^{\ell m}$ of type profiles $(x_1,\dots,x_m)$, and $C_{r+1}\subseteq C_r$ for all $r\ge 1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [On a Theorem of Scarf, The Review of Economic Studies 30 (1963), 177-180](https://doi.org/10.2307/2296318)
