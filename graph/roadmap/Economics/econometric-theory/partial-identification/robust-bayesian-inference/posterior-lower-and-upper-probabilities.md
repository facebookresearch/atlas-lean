# Posterior lower and upper probabilities as containment and hitting probabilities

In the setting of [the multiple-prior class](multiple-prior-class.md), assume:

1. the prior $\pi_\phi$ is a probability measure, absolutely continuous with respect to a $\sigma$-finite measure on $(\Phi, \mathfrak{B})$, with $\pi_\phi(g(\Theta)) = 1$, so that $IS_\theta(\phi)$ and $IS_\eta(\phi)$ are nonempty for $\pi_\phi$-almost every $\phi$;
2. $g$ is measurable and $IS_\theta(\phi)$ is a closed subset of $\Theta$ for $\pi_\phi$-almost every $\phi$;
3. $h$ is measurable and $IS_\eta(\phi) = h(IS_\theta(\phi))$ is a closed subset of $H$ for $\pi_\phi$-almost every $\phi$.

**Theorem.** For every $D \in \mathfrak{D}$,

$$
\pi_{\eta \mid Y *}(D) = \pi_{\phi \mid Y}\bigl(\{\phi : IS_\eta(\phi) \subseteq D\}\bigr), \qquad
\pi^*_{\eta \mid Y}(D) = \pi_{\phi \mid Y}\bigl(\{\phi : IS_\eta(\phi) \cap D \ne \emptyset\}\bigr).
$$

The source proves this in its Appendix A along the following route, first for $\eta = \theta$ and a set $A \in \mathfrak{A}$:

1. (Lemma A.1) $\{\phi : IS_\theta(\phi) \cap A \ne \emptyset\} \in \mathfrak{B}$ for every $A \in \mathfrak{A}$, and likewise for $IS_\eta$ and $D \in \mathfrak{D}$, so the sets in the theorem are measurable.
2. (Lemma A.2) For every $\pi_{\theta \mid \phi} \in \Pi_{\theta \mid \phi}$,

    $$
    \mathbf{1}\{IS_\theta(\phi) \subseteq A\} \le \pi_{\theta \mid \phi}(A)
    $$

    for $\pi_\phi$-almost every $\phi$, because on

    $$
    \Phi_1^A = \{\phi : IS_\theta(\phi) \subseteq A,\ IS_\theta(\phi) \ne \emptyset\}
    $$

    the identified set lies in $A$.

3. (Lemma A.3) The bound is attained: split $g(\Theta)$ into $\Phi_0^A$ (identified set disjoint from $A$), $\Phi_1^A$ and $\Phi_2^A$ (identified set meeting both $A$ and its complement), choose a measurable selection $\xi_A(\phi) \in IS_\theta(\phi) \setminus A$ on $\Phi_2^A$, and replace any member of $\Pi_{\theta \mid \phi}$ by the point mass at $\xi_A(\phi)$ on $\Phi_2^A$.
4. Integrating the attained pointwise lower bound against $\pi_{\phi \mid Y}$ in

    $$
    \pi_{\theta \mid Y}(A) = \int_\Phi \pi_{\theta \mid \phi}(A)\, d\pi_{\phi \mid Y}(\phi)
    $$

    gives the lower probability; the upper probability follows by conjugacy; the case of general $\eta$ follows from

    $$
    \{\phi : IS_\theta(\phi) \subseteq h^{-1}(D)\} = \{\phi : IS_\eta(\phi) \subseteq D\}.
    $$

## Depends on

- [Set-identified models and the multiple-prior class of a reduced-form prior](multiple-prior-class.md)

## Proof depends on

- [Regular conditional distribution](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md): the conditional priors and the decomposition of the posterior of $\theta$.

## Sources

- R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models", *Econometrica* 89(4):1519–1556, 2021, <https://doi.org/10.3982/ECTA16773>: Section 2.3, Assumption 1 and Theorem 1 with footnote 5; Appendix A, Lemmas A.1–A.3 with their proofs and the proof of Theorem 1.
