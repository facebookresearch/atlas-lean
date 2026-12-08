# Unconstrained lockdown is matrix balancing

This page asks how to compute the cheapest non-uniform lockdown that makes infections on a mobility network decay at a prescribed rate, when the lockdown may also raise activity at some locations. It treats the network SIS model and a two-class COVID-19 model.

**Setting.** Use the network SIS model and mobility-based mixing matrix $A=CB^\top$ of [Decay-rate certificate for the network SIS model](decay-rate-certificate-for-the-network-sis-model.md). There are $n$ locations. $x_i$ is the fraction of infected people at location $i$, $a_{ij}$ (the entries of $A$) is the rate at which infection flows from location $j$ to location $i$, $\beta$ is the transmission rate, $\gamma$ is the recovery rate and $I$ is the identity matrix. For a square matrix $M$, $\lambda_{\max}(M)$ is the largest real part of an eigenvalue of $M$. With $N_i$ the population of location $i$ and $\tau_{il}$ the rate at which people travel from location $i$ to location $l$, the mixing matrix is $a_{ij}=\sum_l\tau_{il}\tau_{jl}N_j/\sum_kN_k\tau_{kl}$, that is $C=\tau$ and $B^\top=D_1\tau^\top D_2$ with $D_1=\mathrm{diag}(\sum_kN_k\tau_{kl})^{-1}$ and $D_2=\mathrm{diag}(N_1,\ldots,N_n)$.

A non-uniform lockdown scales activity at each destination $l$ by $z_l\in(0,1]$ (combining reduced transmission per contact and reduced travel there), giving the post-lockdown matrix

$$A(z)=C\,\mathrm{diag}(z)\,B^\top,$$

where $\mathrm{diag}(z)$ is the diagonal matrix with diagonal $z$. The economic cost is $c(z)=\sum_lc_l\big(z_l^{-1}-1\big)$, where $c_l>0$ weights location $l$ (for instance its employment). The cost vanishes at $z_l=1$ and blows up under complete closure. Given a target decay rate $\alpha$, the *constrained lockdown problem* minimizes $c(z)$ over $z\in(0,1]^n$ subject to $\lambda_{\max}(\beta A(z)-\gamma I)\le-\alpha$. The *unconstrained* problem drops the upper bound $z_l\le1$ (it may increase activity somewhere).

The two-class COVID-19 network model splits the infected at location $i$ into asymptomatic $x^{\text a}_i$ and symptomatic $x^{\text s}_i$, with susceptible fraction $s_i$:

$$\dot s_i=-s_i\sum_j a_{ij}(\beta^{\text a}x^{\text a}_j+\beta^{\text s}x^{\text s}_j),\quad \dot x^{\text a}_i=s_i\sum_j a_{ij}(\beta^{\text a}x^{\text a}_j+\beta^{\text s}x^{\text s}_j)-(\epsilon+r^{\text a})x^{\text a}_i,\quad \dot x^{\text s}_i=\epsilon x^{\text a}_i-r^{\text s}x^{\text s}_i.$$

Here $\beta^{\text a}$ and $\beta^{\text s}$ are the transmission rates, and $r^{\text a}$ and $r^{\text s}$ are the recovery rates of asymptomatic and symptomatic infected people. $\epsilon$ is the rate at which symptoms develop. With $s(t_0)$ the vector of susceptible fractions at the start time $t_0$, the decay matrix is

$$M(t_0)=\begin{pmatrix}\beta^{\text a}\,\mathrm{diag}(s(t_0))A-(\epsilon+r^{\text a})I & \beta^{\text s}\,\mathrm{diag}(s(t_0))A\\ \epsilon I & -r^{\text s}I\end{pmatrix}.$$

The target decay rate $\alpha$ is *admissible* when $0\le\alpha<\gamma$ in the SIS case and $0\le\alpha<\min(\epsilon+r^{\text a},r^{\text s})$ in the COVID-19 case. The reduction subtracts from a nonnegative matrix the diagonal matrix $(\gamma-\alpha)I$ in the SIS case, or the diagonal matrix with entries $\epsilon+r^{\text a}-\alpha$ and $r^{\text s}-\alpha$ in the COVID-19 case, and these entries must be positive. *Matrix balancing* of a nonnegative matrix means finding a diagonal similarity that equalizes its row and column sums.

**Theorem.** Suppose the positive entries of $A$ form a strongly connected graph, the target decay rate $\alpha$ is admissible (and, for the COVID-19 variant, the susceptible fractions $s(t_0)$ are positive). The unconstrained lockdown problem, for the SIS model and for the two-class COVID-19 network model (with decay constraint $\lambda_{\max}(M(t_0))\le-\alpha$, $A$ replaced by $A(z)$), reduces to matrix balancing and can be solved in time nearly linear in the number of nonzero entries of $A$.

## Expansion

A matrix $P=L-D$ with $L\ge0$ and a diagonal $D>0$ such that $P$ and $D^{-1}L$ are strongly connected is continuous-time stable if and only if $D^{-1}L$ is discrete-time stable, if and only if there is $d>0$ with $D^{-1}Ld\le d$ (Lemma 4.7(2)–(3) of the supplement; these non-strict equivalences need strong connectivity). Since $\lambda_{\max}(C\,\mathrm{diag}(z)B^\top)=\lambda_{\max}(\mathrm{diag}(z)B^\top C)$, the decay constraint becomes the existence of a positive vector certifying that $\mathrm{diag}(z)\,\beta B^\top C/(\gamma-\alpha)$ has spectral radius at most $1$ (for $0\le\alpha<\gamma$). Minimizing $\sum_lc_l/z_l$ under this spectral constraint is a *stability scaling problem*: choose diagonal scalings $q_l=1/z_l$ of minimum weighted sum making $\mathrm{diag}(q)^{-1}P$ stable. Its optimality conditions are exactly those of balancing a positive matrix (finding a diagonal similarity that equalizes row and column sums), for which near-linear time algorithms exist.

## Depends on

- [Decay-rate certificate for the network SIS model](decay-rate-certificate-for-the-network-sis-model.md)

## Proof depends on

None.

## Sources

- Qianqian Ma, Yang-Yu Liu, Alex Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923 (2020): Supplementary Information, "Lockdown Design", main theorem, part 1 (summarized in Results, "Main theoretical contribution"). <https://doi.org/10.48550/arXiv.2010.12923> Published version: IEEE Transactions on Automatic Control 69 (2024) 4538–4553, <https://doi.org/10.1109/tac.2023.3340556>.
