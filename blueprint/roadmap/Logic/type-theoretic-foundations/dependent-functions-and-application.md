# Dependent functions and application

For a type $A$ in a universe $\mathcal U$ and a family of small types $B(x)$ in context $x:A$, the dependent function type $\prod_{x:A} B(x)$ is in $\mathcal U$. From $b(x):B(x)$ one obtains $\lambda x.b(x):\prod_{x:A} B(x)$. Applying $f:\prod_{x:A} B(x)$ to $a:A$ produces $f(a):B(a)$.

The computation rule is judgmental: $(\lambda x.b(x))(a)\equiv b(a)$, with capture-avoiding substitution of $a$ for $x$. A constant family gives the ordinary function type; for a varying family the codomain cannot be specified independently of the argument.

## Depends on

None.

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics*, first edition (2013), [book](https://homotopytypetheory.org/book/), §1.4 (formation, introduction, application and computation).
