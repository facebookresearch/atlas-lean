# Bikhchandani-Mamer LP characterization of equilibrium with indivisibilities

Bikhchandani and Mamer showed that an exchange economy with indivisible objects and quasilinear money has a competitive equilibrium with item prices exactly when the linear relaxation of the efficient allocation problem has an integral optimum.

**Setting.** A finite set $N$ of agents and a finite set $\Omega$ of distinct indivisible objects, each in one unit. Agent $i$ has value $v_i:2^{\Omega}\to\mathbb{R}$ with $v_i(\varnothing)=0$ and utility $v_i(S)+m_i$, quasilinear in money; initial ownership of objects affects only money holdings. An equilibrium is a price vector $p\in\mathbb{R}^{\Omega}_{+}$ and disjoint bundles $(S_i)_{i\in N}$ with $S_i\in\arg\max_{S\subseteq\Omega}\{v_i(S)-\sum_{\omega\in S}p_\omega\}$ for every $i$ and $p_\omega=0$ for every unassigned object.

**Theorem (Bikhchandani and Mamer 1997).** An equilibrium exists if and only if the linear program

$$
\max\sum_{i\in N}\sum_{S\subseteq\Omega}v_i(S)\,z_{iS}\quad\text{s.t.}\quad\sum_{S}z_{iS}\le 1\ (i\in N),\quad\sum_{i\in N}\sum_{S\ni\omega}z_{iS}\le 1\ (\omega\in\Omega),\quad z\ge 0
$$

has an optimal solution with all $z_{iS}\in\{0,1\}$, equivalently its optimal value equals the maximal total value over allocations of disjoint bundles. Every equilibrium allocation is efficient, and equilibrium prices are the object components of optimal dual solutions.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Bikhchandani and Mamer (1997), Competitive Equilibrium in an Exchange Economy with Indivisibilities, Journal of Economic Theory 74, 385-413](https://doi.org/10.1006/jeth.1996.2269)
