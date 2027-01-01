# Conditioning vector

Let $(\Omega, P)$ be a probability space, $n$ and $k$ natural
numbers, and $X : \Omega \to \mathbb{R}$, $E : \Omega \to \mathbb{R}^n$ and
$Z : \Omega \to \mathbb{R}^k$ maps (the regressor, the unobservables and the observed vector).
Then $Z$ is a conditioning vector for $X$ and $E$ under $P$ when, for almost every value
$(x, z)$ of $(X, Z)$ (almost everywhere for the pushforward of $P$ under $(X, Z)$), Mathlib's
conditional distribution kernel `condDistrib` of $E$ given $(X, Z)$, evaluated at $(x, z)$,
equals the one of $E$ given $Z$, evaluated at $z$. No measurability is assumed. When $X$, $E$
and $Z$ are almost everywhere measurable for $P$ (measurable maps in particular), each kernel
disintegrates the corresponding joint law: the law of $(X, Z)$ combined with the kernel of $E$
given $(X, Z)$ is the law of $((X, Z), E)$, and likewise with $Z$ in place of $(X, Z)$. The
kernels are then conditional laws of $E$ given $(X, Z)$ and given $Z$, and the condition says
that, given $Z$, the law of the unobservables does not depend on the regressor. For a map that
is not almost everywhere measurable, Mathlib defines the pushforward of a nonzero measure to be
an arbitrary Dirac mass, and the kernels built from such pushforwards need not have this
meaning.

## Sources

- [J. G. Altonji and R. L. Matzkin, *Cross section and panel data estimators for nonseparable models with endogenous regressors* (§2.1, Assumption 2.1, p. 1060)](<http://www.econ.ucla.edu/rmatzkin/research/altonjimatzkin.pdf>). What the authors state: the vector $z$ satisfies $f(\varepsilon \mid x, z) = f(\varepsilon \mid z)$, an equality of conditional densities of the unobservables. This definition's own conventions, not the source's: the formulation with Mathlib's conditional distribution kernels holding almost everywhere, the domains $\mathbb{R}$, $\mathbb{R}^n$ and $\mathbb{R}^k$, and the absence of measurability assumptions.
