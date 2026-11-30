# V = L implies the generalized continuum hypothesis

The *generalized continuum hypothesis* GCH is the sentence of the language of set theory
expressing $\forall \alpha \in \mathrm{On}\ (2^{\aleph_\alpha} = \aleph_{\alpha+1})$: for every infinite
cardinal $\aleph_\alpha$, the power set of $\aleph_\alpha$ has cardinality $\aleph_{\alpha+1}$. Then

$$\mathrm{ZFC} \vdash (V = L) \to \mathrm{GCH}.$$

Since ZF proves that $V = L$ implies AC, also $\mathrm{ZF} \vdash (V = L) \to \mathrm{AC} \land \mathrm{GCH}$.
The instance $\alpha = 0$ is the continuum hypothesis.

## Depends on

- [Axiom of constructibility V = L](axiom-of-constructibility.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../zermelo-fraenkel-axioms/zfc-axioms.md)

## Proof depends on

- [V = L implies the axiom of choice](v-equals-l-implies-choice.md)
- [Absoluteness of the constructible hierarchy](absoluteness-of-constructible-hierarchy.md)
- [Lévy reflection theorem](../transitive-models-and-absoluteness/reflection-theorem.md)
- [Countable elementary submodels of (M, ∈)](../transitive-models-and-absoluteness/countable-elementary-submodel.md)
- [Mostowski collapse of an extensional set](../transitive-models-and-absoluteness/mostowski-collapse.md)

## Expansion

The source's proof goes through two lemmas that need pages of their own before this node is ready:
a bound on $\Sigma_1$-defined operations (if $y = f(x)$ is defined by a $\Sigma_1$ formula, then
$|f(x)|$ is at most the larger of the cardinality of the transitive closure of $x$ and $\aleph_0$),
proved by reflecting the defining formula to some $V_\beta$, taking an elementary submodel of
$(V_\beta, \in)$ of cardinality at most $\max(|\mathrm{TC}(\{x\})|, \aleph_0)$ that contains the
transitive closure of $\{x\}$, and collapsing it; and its consequences in ZFC that
$|L_\alpha| = |\alpha|$ for $\alpha \ge \omega$, and that for every constructible $x$ the least
$\alpha$ with $x \in L_\alpha$ satisfies $|\alpha| \le \max(|\mathrm{TC}(x)|, \aleph_0)$. The proof
then shows $\mathcal{P}(\aleph_\alpha) \subseteq L_{\aleph_{\alpha+1}}$ under $V = L$.

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Section 2.4.2: Definition 2.38,
  Lemma 2.39, Proposition 2.40, Lemma 2.41 and Theorem 2.42,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
