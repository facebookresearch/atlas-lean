# Acemoglu–Ozdaglar–Tahbaz-Salehi robust-yet-fragile networks

Among regular interbank networks with equal total obligations, the complete network is the most stable and the ring the least when shocks are small, but beyond a shock threshold the complete network becomes as fragile as the ring and both are least stable.

**Setting.** There are $n\ge 3$ banks. Bank $i$ owes $y_{ij}\ge 0$ to bank $j$ and the network is regular: $\sum_j y_{ij}=\sum_j y_{ji}=y>0$ for every $i$. Each bank has a senior outside liability $v>0$ and outside assets whose return is $a>v$ in normal times and $a-\varepsilon$ for one bank hit by a shock $\varepsilon>0$. Assume no proceeds from premature liquidation and take the shock to be uniformly located. The positive normal buffer is $a-v$. Payments follow the Eisenberg–Noe clearing rule: the payment vector $x$ satisfies

$$
x_{ij}=\min\Big\{y_{ij},\ \frac{y_{ij}}{y}\Big(e_i+\sum_{k}x_{ki}-v\Big)^{+}\Big\},
$$

where $e_i$ is bank $i$'s outside return; the greatest such fixed point exists by Tarski's theorem and is used throughout. Stability is the expected number of non-defaulting banks and resilience the expected total payoff, under a uniformly located single shock.

**Theorem (Acemoglu, Ozdaglar and Tahbaz-Salehi 2015).** There is a threshold $\varepsilon^*>0$ such that:

1. If $\varepsilon<\varepsilon^*=n(a-v)$ and $y$ exceeds the small-shock liability threshold of Proposition 4, the complete network ($y_{ii}=0$ and $y_{ij}=y/(n-1)$ for $i\ne j$) attains the greatest stability and resilience among regular networks, and the ring attains the least.
2. if $\varepsilon>\varepsilon^*$ and $y$ exceeds a further threshold, the complete and ring networks are the least stable and least resilient regular networks, while networks that are weakly connected in the paper's sense perform strictly better: some group of banks has claims on and liabilities to the other banks below a bound given by the outside buffers. (Weak connectedness of the graph is not meant; the ring has it too.)

## Expansion

- For small shocks, the excess loss of the hit bank is spread evenly over $n-1$ creditors in the complete network and absorbed by their buffers.
- For large shocks, the loss exceeds the total buffer of the system; full dispersal then drags every bank into default, as does the chain of full exposures in the ring.
- Sparse weakly connected networks confine large losses to a component, which delivers the strict improvement.

## Depends on

None.

## Proof depends on

None.

## Sources

- Acemoglu, D., Ozdaglar, A. and Tahbaz-Salehi, A. (2015). Systemic risk and stability in financial networks. American Economic Review 105(2), 564–608. [doi:10.1257/aer.20130456](https://doi.org/10.1257/aer.20130456)
