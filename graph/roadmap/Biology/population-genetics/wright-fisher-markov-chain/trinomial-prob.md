# Trinomial sampling probability

For natural numbers $N$, $n_1$, $n_2$, $n_3$, viabilities
$w$ and a real number $p$,

$$\frac{N!}{n_1!\,n_2!\,n_3!}\Bigl(\frac{p^2 w_{AA}}{\bar w}\Bigr)^{n_1}\Bigl(\frac{2p(1 - p)
w_{Aa}}{\bar w}\Bigr)^{n_2}\Bigl(\frac{(1 - p)^2 w_{aa}}{\bar w}\Bigr)^{n_3},$$

where $\bar w$ is `diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]]`, which is
$p^2 w_{AA} + 2p(1 - p) w_{Aa} + (1 - p)^2 w_{aa}$, and $0^0 = 1$.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics* (version of December 2019), Section VII.8, p. 321, (VII-71).
