# Constrained lockdown as a covering SDP

This page asks how to compute the cheapest lockdown that only reduces activity and makes infections decay at a prescribed rate. It treats the network SIS and COVID-19 models on a mobility network, in the case where spread within some locations is too weak for the high-spread assumption.

**Setting.** Use the network SIS model and mobility-based mixing matrix $A=CB^\top$ of [Decay-rate certificate for the network SIS model](decay-rate-certificate-for-the-network-sis-model.md). There are $n$ locations. $a_{ij}$ (the entries of $A$) is the rate at which infection flows from location $j$ to location $i$, $\beta$ is the transmission rate, $\gamma$ is the recovery rate and $I$ is the identity matrix. For a square matrix $M$, $\lambda_{\max}(M)$ is the largest real part of an eigenvalue of $M$. $N_i$ is the population of location $i$, and $\tau=(\tau_{il})$ is the matrix of the rates at which people travel from location $i$ to location $l$. The mixing matrix is $a_{ij}=\sum_l\tau_{il}\tau_{jl}N_j/\sum_kN_k\tau_{kl}$, that is $C=\tau$ and $B^\top=D_1\tau^\top D_2$ with $D_1=\mathrm{diag}(\sum_kN_k\tau_{kl})^{-1}$ and $D_2=\mathrm{diag}(N_1,\ldots,N_n)$.

A non-uniform lockdown scales activity at each destination $l$ by $z_l\in(0,1]$, giving the post-lockdown matrix

$$A(z)=C\,\mathrm{diag}(z)\,B^\top,$$

with economic cost $c(z)=\sum_lc_l\big(z_l^{-1}-1\big)$, where $c_l>0$ weights location $l$ (for instance its employment). Given a target decay rate $\alpha$, the *constrained lockdown problem* minimizes $c(z)$ over $z\in(0,1]^n$ subject to $\lambda_{\max}(\beta A(z)-\gamma I)\le-\alpha$.

The two-class COVID-19 network model splits the infected at location $i$ into asymptomatic $x^{\text a}_i$ and symptomatic $x^{\text s}_i$, with susceptible fraction $s_i$:

$$\dot s_i=-s_i\sum_j a_{ij}(\beta^{\text a}x^{\text a}_j+\beta^{\text s}x^{\text s}_j),\quad \dot x^{\text a}_i=s_i\sum_j a_{ij}(\beta^{\text a}x^{\text a}_j+\beta^{\text s}x^{\text s}_j)-(\epsilon+r^{\text a})x^{\text a}_i,\quad \dot x^{\text s}_i=\epsilon x^{\text a}_i-r^{\text s}x^{\text s}_i.$$

Here $\beta^{\text a}$ and $\beta^{\text s}$ are the transmission rates, and $r^{\text a}$ and $r^{\text s}$ are the recovery rates of asymptomatic and symptomatic infected people. $\epsilon$ is the rate at which symptoms develop. With $s(t_0)$ the vector of susceptible fractions at the start time $t_0$, its decay constraint is $\lambda_{\max}(M(t_0))\le-\alpha$, with $A$ replaced by $A(z)$ in

$$M(t_0)=\begin{pmatrix}\beta^{\text a}\,\mathrm{diag}(s(t_0))A-(\epsilon+r^{\text a})I & \beta^{\text s}\,\mathrm{diag}(s(t_0))A\\ \epsilon I & -r^{\text s}I\end{pmatrix}.$$

The *high-spread assumption* requires, with the transmission rate absorbed into $C$ and $B$, that $\mathrm{diag}(B^\top C)\ge\gamma$ entrywise. $\tilde O(\cdot)$ hides factors logarithmic in the remaining problem parameters.

**Theorem.** Suppose the positive entries of $A$ form a strongly connected graph (and, for the COVID-19 variant, the susceptible fractions $s(t_0)$ are positive). Without the high-spread assumption, when $C=\tau$, $B^\top=D_1\tau^\top D_2$ with $\tau$ strongly connected with positive diagonal, the constrained problem for the SIS and COVID-19 models is a covering semidefinite program solvable in $\tilde O(n^3)$ time. (The source's statement also lists a network SIR model, which it does not define separately; its main text notes that $\beta^{\text s}=\epsilon=r^{\text s}=0$ reduces the COVID-19 model to SIR.)

## Expansion

When local transmission is not high everywhere, the box constraint $z_l\le1$ may bind. One then obtains a diagonal subtraction problem expressible as a covering semidefinite program.

## Depends on

- [Decay-rate certificate for the network SIS model](decay-rate-certificate-for-the-network-sis-model.md)

## Proof depends on

None.

## Sources

- Qianqian Ma, Yang-Yu Liu, Alex Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923 (2020): Supplementary Information, "Lockdown Design", main theorem, part 3 (summarized in Results, "Main theoretical contribution"). <https://doi.org/10.48550/arXiv.2010.12923> Published version: IEEE Transactions on Automatic Control 69 (2024) 4538–4553, <https://doi.org/10.1109/tac.2023.3340556>.
