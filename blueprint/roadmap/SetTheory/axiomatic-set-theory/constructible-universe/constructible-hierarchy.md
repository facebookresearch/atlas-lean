# The constructible hierarchy and the constructible universe L

Work in ZF. The *constructible hierarchy* $(L_\alpha)_{\alpha \in \mathrm{On}}$ is defined by
transfinite recursion using the definable power set:

$$L_0 = \emptyset, \qquad L_{\alpha+1} = \mathrm{Def}(L_\alpha), \qquad L_\lambda = \bigcup_{\beta < \lambda} L_\beta \ \text{ for limit } \lambda.$$

The *constructible universe* is the class $L = \bigcup_{\alpha \in \mathrm{On}} L_\alpha$, defined by
the formula $x \in L \equiv \exists \alpha \in \mathrm{On}\ (x \in L_\alpha)$; its elements are the
*constructible sets*. The relation $y = L_\alpha$ is expressed by a $\Sigma_1$ formula of the
language of set theory.

## Depends on

- [Definable power set](definable-power-set.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Section 2.3: the recursion before
  Definition 2.16, Definition 2.16, and Fact 2.29 ($y = L_\alpha$ is $\Sigma_1$),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
