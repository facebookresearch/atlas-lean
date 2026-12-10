# Σ₁ formulas are upward absolute for transitive classes

A formula of the language of set theory is *strictly $\Sigma_1$* if it has the form
$\exists \vec y\ \psi(\vec y, \vec x)$ with $\psi$ a $\Delta_0$ formula, and *strictly $\Pi_1$* if it
has the form $\forall \vec y\ \psi(\vec y, \vec x)$ with $\psi$ a $\Delta_0$ formula; a *$\Sigma_1$*
(resp. *$\Pi_1$*) formula is one that ZF proves equivalent to a strictly $\Sigma_1$ (resp.
strictly $\Pi_1$) formula. Let $C_{\vec p}$ be a class defined by a formula $C(x, \vec p)$ with
parameters $\vec p$. Then for every strictly $\Sigma_1$ formula $\varphi(\vec x)$,

$$\mathrm{ZF} \vdash \forall \vec p\,\bigl(C_{\vec p} \text{ is transitive} \to \forall \vec x \in C_{\vec p}\ (\varphi^{C_{\vec p}}(\vec x) \to \varphi(\vec x))\bigr),$$

and dually for every strictly $\Pi_1$ formula $\varphi(\vec x)$, with
$\varphi(\vec x) \to \varphi^{C_{\vec p}}(\vec x)$. If $C_{\vec p}$ is moreover a transitive model of ZF,
the same holds for $\Sigma_1$ and $\Pi_1$ formulas, since the equivalences
witnessing these classes then hold in $C_{\vec p}$ as well; hence $\Delta_1$ formulas, those both $\Sigma_1$
and $\Pi_1$, are absolute for transitive models of ZF.

## Depends on

- [Δ₀ formulas are absolute for transitive classes](delta-zero-absoluteness.md)
- [Relativization of a formula to a class or set](relativization-of-a-formula-to-a-class-or-set.md)
- [Transitive model of a theory](transitive-model-of-a-theory.md)

## Proof depends on

- [Relativizing derivations to a nonempty class](relativizing-derivations.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Definition 1.28, Proposition 1.29,
  Definition 1.30, Definition 1.33 and Proposition 1.34 (stated there for any standard extension of
  ZF; here for ZF itself), <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
