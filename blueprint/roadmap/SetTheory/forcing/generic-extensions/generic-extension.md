# Names and the generic extension M[G]

Let $M$ be a transitive model of ZFC, $(P, \le, 1_P) \in M$ a forcing notion and $G$ a filter on
$P$. Every element $\dot x \in M$ is used as a *name*. Its *$G$-interpretation* is defined by
recursion on the well-founded relation "$\dot y \mathrel{R} \dot x$ iff $(\dot y, u) \in \dot x$ for
some $u$":

$$\dot x^G = \{\dot y^G : \exists p \in G\ (\dot y, p) \in \dot x\}.$$

The *extension* of $M$ by $G$ is $M[G] = \{\dot x^G : \dot x \in M\}$; when $G$ is $M$-generic it is
a *generic extension*. The *canonical name* of $x \in M$ is defined by $\in$-recursion as
$\check x = \{(\check y, 1_P) : y \in x\}$, and $\dot G = \{(\check p, p) : p \in P\}$ is the
canonical name of the filter; then $\check x^G = x$ for $x \in M$ and $\dot G^G = G$, so
$M \cup \{G\} \subseteq M[G]$.

Many texts restrict names to *$P$-names*: the sets $u$ all of whose elements are pairs $(v, p)$
with $v$ a $P$-name and $p \in P$, defined by recursion on rank inside the ground model.

## Depends on

- [Forcing notions and generic filters](generic-filter.md)
- [Relativization of a formula to a class or set](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](../../axiomatic-set-theory/transitive-models-and-absoluteness/transitive-model-of-a-theory.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)

## Proof depends on

- [Membership induction in ZF](../../axiomatic-set-theory/zermelo-fraenkel-axioms/foundation-equivalent-to-epsilon-induction.md): evaluating the canonical name gives $\check x^G=x$ (Koepke, Lemma 48).

## Expansion

Separate the two recursions. Valuation of names uses well-founded recursion in the ambient universe with the filter $G$ as a parameter; it does not require $G\in M$. To obtain $\check x$ and $\dot G$ **in the ground model**, use recursion there with the forcing notion as a parameter. Koepke, §6, Theorems 32 and 34 give the conditions for agreement of recursive terms with their interpretations in a transitive model; §8, Lemma 51 uses this for the filter name. Membership induction in Lemma 48 verifies a value after the name is constructed, not the existence of the name in $M$.

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 8, Definition 44, Definition 47 and Lemma 48, Definition 50 and Lemma 51, and Section 9,
  Definition 53, <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 3, Section 3.3.2–3.3.3: Definition 3.31
  and Lemma 3.32 (recursive $P$-names) and the interpretation of recursive $P$-names,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap3.pdf>.
