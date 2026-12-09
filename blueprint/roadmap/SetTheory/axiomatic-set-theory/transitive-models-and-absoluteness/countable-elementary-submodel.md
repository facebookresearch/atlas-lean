# Countable elementary submodels of (M, ∈)

Work in ZFC. Let $M$ be a nonempty set and $X \subseteq M$. Then there is a set $N$ with
$X \subseteq N \subseteq M$ and $|N| \le |X| + \aleph_0$ such that every formula of the language of
set theory is absolute between $N$ and $M$: for each formula $\varphi(x_1, \dots, x_k)$ and all
$x_1, \dots, x_k \in N$, $\varphi^N(x_1, \dots, x_k) \leftrightarrow \varphi^M(x_1, \dots, x_k)$.
Here "every formula" is a single statement of ZFC, about the codes of all formulas and the
satisfaction relations of $(N, \in)$ and $(M, \in)$; for each formula given in the metatheory it
yields the displayed equivalence of relativizations. With $X = \emptyset$, $N$ is countable.

## Depends on

- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../zermelo-fraenkel-axioms/zfc-axioms.md)
- [Codes of formulas and internal satisfaction](codes-of-formulas-and-satisfaction.md)

## Proof depends on

- [Internal satisfaction agrees with relativization](internal-satisfaction-agrees-with-relativization.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 7, Theorem 36 (downward Löwenheim–Skolem theorem, ZFC),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Theorem 2.6 (Löwenheim–Skolem, with
  AC) and Proposition 2.5, <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
