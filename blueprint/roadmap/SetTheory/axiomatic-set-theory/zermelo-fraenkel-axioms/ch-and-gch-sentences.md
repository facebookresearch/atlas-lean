# CH and GCH as sentences of the language of set theory

Work in ZFC, where cardinalities, the alephs $\aleph_\alpha$ and $2^\kappa = |\mathcal{P}(\kappa)|$ are
introduced by definitions that can be eliminated in favour of formulas of the language of set
theory with only $\in$.

- The *continuum hypothesis* CH is the sentence $2^{\aleph_0} = \aleph_1$: the power set of $\omega$
  is equinumerous with $\aleph_1$, the least uncountable cardinal.
- The *generalized continuum hypothesis* GCH is the sentence
  $\forall \alpha \in \mathrm{On}\ (2^{\aleph_\alpha} = \aleph_{\alpha+1})$: for every infinite
  cardinal $\aleph_\alpha$, the power set of $\aleph_\alpha$ is equinumerous with
  $\aleph_{\alpha+1}$.

ZFC proves that GCH implies CH (the instance $\alpha = 0$). These are sentences of the object
theory, about which statements such as "ZFC + CH is consistent" are made. They are different from
a statement about the cardinals of one fixed model, such as the
[continuum hypothesis](../../cardinal-arithmetic/continuum-hypothesis/continuum-hypothesis.md) for
the cardinals of Lean's universes, which is a statement about one model rather than about
derivability or independence.

## Depends on

- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](zfc-axioms.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Definition 1.14 and Proposition 1.16
  (elimination of defined symbols), <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>,
  and Chapter 2, Section 2.4.2 (GCH, which uses AC to define $2^{\aleph_\alpha}$),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 1 (ZFC + CH and ZFC + $\lnot$CH) and Section 13 ("the violation of CH means that
  $2^{\aleph_0} > \aleph_1$"),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
