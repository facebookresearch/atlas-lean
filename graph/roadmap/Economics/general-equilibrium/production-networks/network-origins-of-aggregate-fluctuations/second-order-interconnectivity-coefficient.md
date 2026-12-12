# Second-order interconnectivity coefficient

For a [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy-and-influence-vector.md) with input–output matrix $W = (w_{ij})$ and degrees $d_i = \sum_j w_{ji}$, the *second-order interconnectivity coefficient* is

$$\tau_2(W) = \sum_{i=1}^n \sum_{j \ne i} \sum_{k \ne i, j} w_{ji}\, w_{ki}\, d_j\, d_k.$$

The coefficient adds, over each supplier $i$, the products of the degrees of distinct pairs of its customers $j, k$, weighted by the shares of good $i$ in their inputs. It is large when high-degree sectors share common suppliers.

## Depends on

- [Cobb–Douglas input–output economy and its influence vector](cobb-douglas-input-output-economy-and-influence-vector.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 3.4, Definition 3 and equation (9), p. 1993.
