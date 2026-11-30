# Every ordinal is constructible

Work in ZF. Each level $L_\alpha$ is transitive, and so is the class $L$. Every ordinal is
constructible: for every ordinal $\alpha$, $\alpha \notin L_\alpha$ and $\alpha \in L_{\alpha+1}$,
so the least $\beta$ with $\alpha \in L_\beta$ is $\alpha + 1$, and $L_\alpha \cap \mathrm{On} = \alpha$.
In particular $\alpha \subseteq L_\alpha$, and $L$ is a proper class.

## Depends on

- [The constructible hierarchy and the constructible universe L](constructible-hierarchy.md)
- [Transitive set](../transitive-sets-and-von-neumann-ordinals/transitive-set.md)

## Proof depends on

- [Δ₀ formulas are absolute for transitive classes](../transitive-models-and-absoluteness/delta-zero-absoluteness.md)
- [Internal satisfaction agrees with relativization](../transitive-models-and-absoluteness/internal-satisfaction-agrees-with-relativization.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Proposition 2.17, Proposition 2.18 and
  its proof (using that "$x$ is an ordinal" is strictly $\Delta_0$, Exercise 1.9 (2), and
  Proposition 1.27), and Corollary 2.19, <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
