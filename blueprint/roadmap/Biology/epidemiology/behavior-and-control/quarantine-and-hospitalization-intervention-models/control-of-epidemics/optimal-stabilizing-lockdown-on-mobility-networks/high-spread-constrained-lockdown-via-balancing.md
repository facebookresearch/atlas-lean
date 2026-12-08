# High-spread constrained lockdown via balancing

This page asks whether the cap on activity at each location changes the cheapest lockdown that makes network SIS infections decay at a prescribed rate. The cap means that a lockdown may only reduce activity. The question is asked for an epidemic that spreads strongly within every location.

**Setting.** Use the network SIS model and mobility-based mixing matrix $A=CB^\top$ of [Decay-rate certificate for the network SIS model](decay-rate-certificate-for-the-network-sis-model.md). There are $n$ locations. $a_{ij}$ (the entries of $A$) is the rate at which infection flows from location $j$ to location $i$, $\beta$ is the transmission rate, $\gamma$ is the recovery rate and $I$ is the identity matrix. For a square matrix $M$, $\lambda_{\max}(M)$ is the largest real part of an eigenvalue of $M$. With $N_i$ the population of location $i$ and $\tau_{il}$ the rate at which people travel from location $i$ to location $l$, $C=\tau$ and $B^\top=D_1\tau^\top D_2$ with $D_1=\mathrm{diag}(\sum_kN_k\tau_{kl})^{-1}$ and $D_2=\mathrm{diag}(N_1,\ldots,N_n)$.

A non-uniform lockdown scales activity at each destination $l$ by $z_l\in(0,1]$, giving the post-lockdown matrix

$$A(z)=C\,\mathrm{diag}(z)\,B^\top,$$

with economic cost $c(z)=\sum_lc_l\big(z_l^{-1}-1\big)$, where $c_l>0$ weights location $l$ (for instance its employment). Given a target decay rate $\alpha$, the *constrained lockdown problem* minimizes $c(z)$ over $z\in(0,1]^n$ subject to $\lambda_{\max}(\beta A(z)-\gamma I)\le-\alpha$. The *unconstrained* problem drops the upper bound $z_l\le1$ (it may increase activity somewhere).

The *high-spread assumption* requires, with the transmission rate absorbed into $C$ and $B$, that $\mathrm{diag}(B^\top C)\ge\gamma$ entrywise. The entry $C_{ii}B_{ii}$ is the spread in location $i$ from same-location trips of its own residents, and it must exceed the recovery rate everywhere. *Matrix balancing* of a nonnegative matrix means finding a diagonal similarity that equalizes its row and column sums.

**Theorem.** Suppose the positive entries of $A$ form a strongly connected graph. For the SIS model under the high-spread assumption the constrained and unconstrained problems coincide, so the constrained problem also reduces to matrix balancing (the source states the analogous result for the COVID-19 model under its Assumption 4.5(2)).

## Expansion

The box constraint $z_l\le1$ never binds when local transmission is high everywhere, which is the result here.

## Depends on

- [Decay-rate certificate for the network SIS model](decay-rate-certificate-for-the-network-sis-model.md)
- [Unconstrained lockdown is matrix balancing](unconstrained-lockdown-is-matrix-balancing.md)

## Proof depends on

- [Unconstrained lockdown is matrix balancing](unconstrained-lockdown-is-matrix-balancing.md)

## Sources

- Qianqian Ma, Yang-Yu Liu, Alex Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923 (2020): Supplementary Information, "Lockdown Design", main theorem, part 2 (summarized in Results, "Main theoretical contribution"). <https://doi.org/10.48550/arXiv.2010.12923> Published version: IEEE Transactions on Automatic Control 69 (2024) 4538–4553, <https://doi.org/10.1109/tac.2023.3340556>.
