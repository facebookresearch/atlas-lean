# Class-count stationary distribution in a BCMP network

In the finite-phase BCMP model with constant external input, discard the order of the customers and their current phases, retaining $n_{ir}$, the number of class-$r$ customers at station $i$. Let $n_i=\sum_r n_{ir}$. Use the same traffic weights $v_{ir}$ and fixed closed-chain populations as for the detailed stationary law. For each station put

$$
g_i((n_{ir})_r)=
\begin{cases}
\displaystyle \frac{n_i!}{\prod_{k=1}^{n_i}\mu_i(k)}\prod_r\frac{v_{ir}^{n_{ir}}}{n_{ir}!}, & \text{FCFS},\\[6pt]
\displaystyle n_i!\prod_r\frac{(v_{ir}b_{ir})^{n_{ir}}}{n_{ir}!}, & \text{processor sharing or preemptive-resume LCFS},\\[6pt]
\displaystyle \prod_r\frac{(v_{ir}b_{ir})^{n_{ir}}}{n_{ir}!}, & \text{infinite server},
\end{cases}
$$

where $b_{ir}$ is mean service work, and $\mu_i(k)$ is the common FCFS completion rate at occupancy $k$. The stationary mass of a feasible count array is $Z_K^{-1}\prod_i g_i((n_{ir})_r)$, with the same finite normalizer as the detailed law; infeasible arrays have mass zero. The factors for the last three station types use the service laws only through their means. This insensitivity concerns the **counts**, not the detailed phase state.

## Proof sketch

Sum the detailed weight over the states with the specified counts. At FCFS, the $n_i!/\prod_r n_{ir}!$ words with those counts have the same weight. At the other stations, summing over phases replaces the phase contributions by $b_{ir}=\sum_h b_{irh}$. Counting the orderings at LCFS yields the same total-count factorial as at processor sharing; at an infinite-server station that factorial is absent. The closed-population constraints depend only on the retained counts, so none of these sums changes the feasible totals.

## Remarks

For a single class, Boxma §7.7 states without proof that replacing some exponential single servers by processor sharing or preemptive-resume LCFS with **general** service times of the same finite means leaves both the [open count law](stationary-product-form-for-an-open-jackson-network.md) and the [closed count law](stationary-product-form-for-a-closed-queueing-network.md) unchanged. Boxma also states insensitivity at infinite-server stations. These are statements about counts, not finite-phase representations of arbitrary service laws. The [symmetric-queue equilibrium law](../../../ComputerScience/computer-systems/queueing-networks/symmetric-queue-insensitive-equilibrium.md) treats general service at an isolated symmetric station.

## Depends on

- [Multiclass traffic equations for BCMP routing](bcmp-multiclass-traffic-equations.md)
- [Coxian service phases at a BCMP station](bcmp-coxian-service-phases.md)
- [FCFS station state and weight in a BCMP network](bcmp-fcfs-station.md)
- [Processor-sharing station state and weight in a BCMP network](bcmp-processor-sharing-station.md)
- [Infinite-server station state and weight in a BCMP network](bcmp-infinite-server-station.md)
- [Preemptive-resume LCFS station state and weight in a BCMP network](bcmp-preemptive-resume-station.md)

## Proof depends on

- [Stationary product form for open, closed, and mixed BCMP networks](bcmp-stationary-product-form.md)
- [Words of given content are counted by the multinomial coefficient](../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/card-words-of-content-eq-multinomial.md)

## Sources

- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §4.1, pp. 254–255 (aggregate states, the three distinct station factors, and summation over detailed states); §5, p. 256 (load-dependent rates).
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology, January 5, 2017, §7.7, pp. 60–61, referring to equations (7.9) and (7.11). The notes give the multiclass double product in words; the factors displayed here are from Baskett et al.
