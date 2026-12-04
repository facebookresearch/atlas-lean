# Waldhausen fibration for a change of weak equivalences

Let $\mathcal W$ have cofibrations and two weak-equivalence classes $v\subseteq w$, both
making Waldhausen categories. Assume $(\mathcal W,w)$ has a cylinder functor satisfying
the cylinder axiom, and $w$ satisfies saturation and extension. Let $\mathcal W^w$
consist of objects $x$ with $0\to x$ in $w$, retaining the $v$-equivalences. Then
$K(\mathcal W^w,v)\to K(\mathcal W,v)\to K(\mathcal W,w)$ is a fiber sequence of
connective K-spectra; its sequence on $K_0$ ends in a surjection onto $K_0(\mathcal
W,w)$.

## Proof sketch

Replace weak equivalences by trivial cofibrations using cylinders and saturation,
identify these with cofiber sequences whose quotient is w-acyclic using extension, and
apply the relative S-construction delooping and additivity.

## Depends on

- [The Waldhausen K-theory spectrum](waldhausen-k-theory-spectrum.md)

## Proof depends on

- [Waldhausen additivity before Morita normalization](raw-waldhausen-additivity.md)

## Sources

- C. A. Weibel, The K-book: An introduction to algebraic K-theory, Graduate Studies in Mathematics 145, AMS, 2013 — [checked edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), V Localization Theorem 2.1 and its proof; IV Definition 8.8.1.
