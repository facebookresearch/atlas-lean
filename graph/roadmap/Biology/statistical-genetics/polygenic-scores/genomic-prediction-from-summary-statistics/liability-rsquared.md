# Liability RSquared

Lee et al. (2012) conversion of an observed-scale prediction $R^2_o$ to the liability scale
under case-control ascertainment, for a population prevalence $K$, a sample case proportion $P$
and a liability threshold $t$; the threshold is a separate argument, meant to satisfy
$\Phi(t) = 1 - K$ with $\Phi$ the standard normal distribution function. Put $z = \varphi(t)$,
the standard normal density at $t$, $C = K^2(1-K)^2 / (P(1-P)z^2)$ and
$a = z(P-K) / (K(1-K))$. The value is $R^2_l = C R^2_o / (1 + C a (a - t) R^2_o)$. Real division
is totalized ($x / 0 = 0$); this definition does not assert a Gaussian-model theorem.
