# Montgomery cost-effectiveness of tradable emission permits

For any initial allocation of emission licenses, a competitive permit market has an equilibrium, and every equilibrium meets the emission target at least total abatement cost, with emissions and the permit price independent of the allocation.

**Setting.** Use the economy of polluting firms with target $\bar E\in(0,\sum_i\bar e_i)$ and permit endowments $l^0=(l_i^0)$ with $l_i^0\ge0$ and $\sum_il_i^0=\bar E$. A competitive equilibrium is a price $\sigma\ge0$ and emissions $e_i\in[0,\bar e_i]$ such that each $e_i$ minimizes $C_i(\bar e_i-e_i)+\sigma(e_i-l_i^0)$, and

$$
\sum_{i=1}^{n}e_i\le\bar E,\qquad \sigma\Bigl(\bar E-\sum_{i=1}^{n}e_i\Bigr)=0.
$$

**Theorem (Montgomery 1972).** For every endowment vector $l^0$ a competitive equilibrium exists. An emission vector is an equilibrium allocation if and only if it is cost-effective, and the equilibrium price is a Lagrange multiplier of the target constraint, so $C_i'(\bar e_i-e_i)=\sigma$ for every firm with $0<e_i<\bar e_i$. The set of equilibrium allocation-price pairs does not depend on $l^0$. If each $C_i$ is strictly convex, the emission vector is unique. In that case, if at least one firm has $0<e_i<\bar e_i$, its first-order condition also gives a unique price; if all firms are at bounds, the supporting prices need not be unique.

## Depends on

- [Economy of polluting firms with abatement costs](emission-abatement-cost-economy.md)

## Proof depends on

None.

## Sources

- [Montgomery (1972), Markets in licenses and efficient pollution control programs, Journal of Economic Theory 5, 395-418](https://doi.org/10.1016/0022-0531(72)90049-x)
