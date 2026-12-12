# Iceberg trade costs between locations

Iceberg trade costs model shipping frictions as a loss of the good itself: to deliver one unit from origin $i$ to destination $n$, a seller must ship $d_{ni}\ge 1$ units, so delivered costs scale by the factor $d_{ni}$.

**Setting.** There is a finite set of locations $\{1,\dots,N\}$ with $N\ge 2$.

**Definition (Iceberg trade-cost matrix).** A matrix $d=(d_{ni})_{n,i=1}^N$ is an iceberg trade-cost matrix if

$$
d_{ni}\in[1,\infty)\ \ \text{for all}\ n,i,\qquad d_{nn}=1\ \ \text{for all}\ n,\qquad d_{nk}\,d_{ki}\ge d_{ni}\ \ \text{for all}\ n,k,i.
$$

The first index is the destination and the second the origin. If a good has unit cost $c$ at origin $i$ and is sold at marginal cost, its delivered price at destination $n$ is $c\,d_{ni}$.

**Conventions.** The matrix is symmetric if $d_{ni}=d_{in}$ for all $n,i$. The ad valorem equivalent of the friction is $d_{ni}-1\ge 0$. The triangle inequality rules out cheaper indirect shipment through a third location. Some sources index origin first and write $\tau_{ij}$ or $t_{ij}$ for the cost of shipping from $i$ to $j$; with that convention $t_{ij}=d_{ji}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Eaton & Kortum (2002), Technology, geography, and trade, Econometrica](https://doi.org/10.1111/1468-0262.00352)
