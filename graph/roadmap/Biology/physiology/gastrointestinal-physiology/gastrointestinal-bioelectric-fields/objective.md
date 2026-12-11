# Objective

The penalized objective of a $K \times T$ weight matrix $W$, for observations $Y$
($N \times T$), a forward matrix $A$ ($N \times D$), a basis $H$ ($K \times D$), a coefficient
$\lambda$ and a penalty index $p$:
$\sum_t \sum_n \big(Y_{n,t} - (A H^{\mathsf T} W)_{n,t}\big)^2 + \lambda\, \mathrm{penalty}_p(W)$,
the squared Euclidean residual summed over the observation times plus $\lambda$ times the selected
penalty.
