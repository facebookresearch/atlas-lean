# Economy of polluting firms with abatement costs

Polluting firms reduce emissions from baseline levels at convex abatement costs; a regulator meets an aggregate emission target or trades off damages using standards, emission charges or tradable permits.

**Setting.** Firms $i=1,\dots,n$ have baseline emissions $\bar e_i>0$, choose abatement $a_i\in[0,\bar e_i]$ and emit $e_i=\bar e_i-a_i$. Abatement cost $C_i:[0,\bar e_i]\to\mathbb{R}_{+}$ is convex and $C^{1}$ with $C_i(0)=0$ and $C_i'\ge0$. Aggregate emissions are $E=\sum_{i}e_i$.

**Definition (Policy problem).** Given a target $\bar E$ with $0<\bar E<\sum_i\bar e_i$, an emission vector is cost-effective if it solves

$$
\min_{e}\ \sum_{i=1}^{n}C_i(\bar e_i-e_i)\quad\text{subject to}\quad\sum_{i=1}^{n}e_i\le\bar E,\ \ 0\le e_i\le\bar e_i.
$$

With a convex increasing damage function $D$, the efficient vector minimizes $\sum_iC_i(\bar e_i-e_i)+D(E)$.

**Definition (Instruments).** A standard imposes $e_i\le\hat e_i$. A charge $\tau\ge0$ makes firm $i$ minimize $C_i(\bar e_i-e_i)+\tau e_i$. A permit system issues endowments $l_i^0\ge0$ with $\sum_il_i^0=\bar E$ and a permit price $\sigma\ge0$; firm $i$ minimizes $C_i(\bar e_i-e_i)+\sigma(e_i-l_i^0)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Baumol and Oates (1988), The Theory of Environmental Policy, 2nd ed., Cambridge University Press](https://doi.org/10.1017/cbo9781139173513)
