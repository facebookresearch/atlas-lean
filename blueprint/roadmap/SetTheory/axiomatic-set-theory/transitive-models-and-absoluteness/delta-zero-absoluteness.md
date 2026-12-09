# Δ₀ formulas are absolute for transitive classes

A formula of the language of set theory is $\Delta_0$ when every quantifier in it is bounded, of the
form $\forall x\,(x \in y \to \dots)$ or $\exists x\,(x \in y \land \dots)$ with $y$ a variable.
Let $C_{\vec p}$ be a class defined by a formula $C(x, \vec p)$ with parameters $\vec p$. Then for
every $\Delta_0$ formula $\varphi(x_1, \dots, x_n)$,

$$\mathrm{ZF} \vdash \forall \vec p\,\bigl(C_{\vec p} \text{ is transitive} \to \forall x_1, \dots, x_n \in C_{\vec p}\ (\varphi^{C_{\vec p}}(x_1, \dots, x_n) \leftrightarrow \varphi(x_1, \dots, x_n))\bigr).$$

This covers a class that ZF proves transitive, and a set (such as a countable transitive model)
that is transitive by hypothesis.

For example "$x \subseteq y$", "$x = \emptyset$", "$z = \{x, y\}$" and "$x$ is transitive" are
expressed by $\Delta_0$ formulas and so have the same meaning in every transitive class.

## Depends on

- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)

## Proof depends on

- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)

The proof is by induction on the formula or derivation, using these definitions.

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Definition 1.26 and Proposition 1.27
  (stated there for any standard extension of ZF; here for ZF itself) and Figure 1.2,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
