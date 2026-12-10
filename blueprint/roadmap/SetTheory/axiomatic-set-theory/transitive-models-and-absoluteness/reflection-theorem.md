# Lévy reflection theorem

Work in ZF. Let $(W_\alpha)_{\alpha \in \mathrm{On}}$ be a class-sequence of sets, defined by a
formula, that is *continuous*: $W_\alpha \subseteq W_\beta$ whenever $\alpha < \beta$, and
$W_\lambda = \bigcup_{\alpha < \lambda} W_\alpha$ for every limit ordinal $\lambda$; let
$W = \bigcup_{\alpha \in \mathrm{On}} W_\alpha$. Then for every finite list
$\varphi_0(\vec x), \dots, \varphi_{n-1}(\vec x)$ of formulas of the language of set theory, ZF
proves: for every ordinal $\theta_0$ there is a limit ordinal $\theta > \theta_0$ such that each
$\varphi_i$ is absolute between $W_\theta$ and $W$, that is,

$$\forall \vec x \in W_\theta\ \bigl(\varphi_i^{W_\theta}(\vec x) \leftrightarrow \varphi_i^{W}(\vec x)\bigr) \quad (i < n).$$

In particular, for the cumulative hierarchy, whose union is the universe under Foundation, every
finite list of formulas is reflected by some $V_\theta$ with $\theta$ arbitrarily large:
$\forall \vec x \in V_\theta\,(\varphi_i^{V_\theta}(\vec x) \leftrightarrow \varphi_i(\vec x))$.
The theorem is a schema, one theorem of ZF for each finite list; it gives no single set reflecting
all formulas at once.

## Depends on

- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)
- [The cumulative hierarchy in ZF](../rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)
- [Foundation holds if and only if every set lies in the cumulative hierarchy](../rank-and-the-von-neumann-hierarchy/foundation-iff-every-set-in-cumulative-hierarchy.md)

## Proof depends on

Koepke, Theorem 8, uses Replacement to form ordinal bounds, recursion on the natural numbers to close under those bounds, and induction on the finite list of formulas. The recursion and suprema here belong to ZF, not to an ambient type-theoretic ordinal.

## Expansion

Koepke, Theorem 8, uses Replacement to form ordinal bounds, recursion on the natural numbers to close under those bounds, and induction on the finite list of formulas. The recursion and suprema here belong to ZF, not to an ambient type-theoretic ordinal. State the missing prerequisites in the same foundational theory before using this node as a proof task.

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 3, Definition 7 and Theorem 8 (Lévy reflection theorem),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Theorem 2.20 (reflection scheme),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
