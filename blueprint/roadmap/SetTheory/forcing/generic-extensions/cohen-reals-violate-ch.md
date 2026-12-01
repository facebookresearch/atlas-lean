# Adding ℵ₂ Cohen reals violates CH

Let $M$ be a countable transitive model of ZFC and $\lambda \in M$ an ordinal with
$\lambda \ge \omega_2^M$. Let $P = \mathrm{Fn}(\lambda \times \omega, 2, \aleph_0)^M$, ordered by
reverse inclusion, and let $G$ be $M$-generic on $P$. Then $F = \bigcup G$ is a function from
$\lambda \times \omega$ to $2$; the reals $c_\alpha \colon \omega \to 2$, $c_\alpha(n) = F(\alpha, n)$,
are pairwise distinct for $\alpha < \lambda$; $M$ and $M[G]$ have the same cardinals; and

$$M[G] \models 2^{\aleph_0} \ge \aleph_2, \quad\text{so } M[G] \models \lnot\mathrm{CH}.$$

## Depends on

- [The generic model theorem](generic-model-theorem.md)
- [Cohen forcing Fn(I, 2, ℵ₀)](cohen-forcing-conditions.md)
- [CH and GCH as sentences of the language of set theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/ch-and-gch-sentences.md)

## Proof depends on

- [Cohen forcing has the countable chain condition](cohen-forcing-is-ccc.md)
- [Forcing with a ccc partial order preserves cardinals](ccc-forcing-preserves-cardinals.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 13 (models for $\lnot$CH: $\lambda$-fold Cohen forcing for
  $\lambda \in [\omega_2^M, \mathrm{On} \cap M)$, claims (1) and (2), Theorem 77, Lemma 78 and the
  computation $\mathrm{card}^{M[G]}(\mathbb{R}) \ge \mathrm{card}^{M[G]}(\lambda) \ge \omega_2^{M[G]}$),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
