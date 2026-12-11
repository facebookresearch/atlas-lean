# With finitely many actions the Receiver's preference is generically discrete

In [the model of Bayesian persuasion](bayesian-persuasion-with-signals.md), suppose $A$ is finite and every action is the unique maximizer at some belief: for every $a \in A$ there is a belief $\mu$ with $a^*(\mu) = \{a\}$. Then the set of beliefs at which the Receiver's preference is not discrete, in the sense of [the benefit result](benefit-from-shared-information-and-a-discrete-preference.md), is contained in finitely many hyperplanes of the affine hull of $\Delta(\Omega)$, and so has measure zero for Lebesgue measure on that $(|\Omega| - 1)$-dimensional affine space.

## Proof sketch

With $A$ finite, if the preference at $\mu$ is not discrete then the Receiver is indifferent at $\mu$ between $\hat a(\mu)$ and some other action, since otherwise half the smallest utility gap is a valid $\varepsilon$. For distinct $a, a'$ let $\beta = (u(a, \omega) - u(a', \omega))_\omega$. If $\beta = c\mathbf{1}$ for a constant $c$, then $\beta \cdot \mu = c$ for every belief $\mu$: for $c \ne 0$ the Receiver is never indifferent between $a$ and $a'$, and $c = 0$ is excluded because then $a$ and $a'$ are tied at every belief, so neither is the unique maximizer at any belief. Otherwise $\beta$ is not a multiple of $\mathbf{1}$, and $\{\mu : \beta \cdot \mu = 0\}$ meets the affine hull $\{\mu : \sum_\omega \mu(\omega) = 1\}$ in a proper affine hyperplane of it, since the functional $\mu \mapsto \beta \cdot \mu$ is not constant on that hull. A finite union of such hyperplanes has measure zero.

## Depends on

- [Benefit from shared information and a discrete preference](benefit-from-shared-information-and-a-discrete-preference.md)

## Proof depends on

None: the proof uses only the definitions.

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section II, Proposition 2, third sentence, and the text after it (p. 2601: the exceptional set has Lebesgue measure zero in $\Delta(\Omega)$), with its proof in Appendix B (Lemma 1, p. 2611). The hypothesis that every action is the unique maximizer at some belief is the one the source's proof uses. This page measures the exceptional set in the affine hull of $\Delta(\Omega)$.
