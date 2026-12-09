# Martingale plans restricted to a component between contact points

Let $\mu \preceq_C \nu$ be probability measures with finite first moment and $I$ an open interval with $u_\mu = u_\nu$ at its finite endpoints. For a martingale plan $\pi$ from $\mu$ to $\nu$, let $\mu_I = \mu|_I$ and $\nu_I$ the second marginal of $\pi|_{I \times \mathbb R}$. Then $\nu_I$ is concentrated on $\bar I$, does not depend on $\pi$, satisfies $\mu_I \preceq_C \nu_I$, and $u_{\nu_I} - u_{\mu_I}$ is $0$ outside $I$ and equals $u_\nu - u_\mu$ on $I$.

## Depends on

- [Finitely optimal sets, irreducible pairs and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md)

## Proof depends on

- [Separation of a martingale plan at a contact point of potentials](separation-at-a-contact-point-of-potentials.md)
- [Potential functions of measures with finite first moment](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/potential-functions-of-measures.md)

## Proof

Applying the separation lemma at each finite endpoint of $I$ gives $\pi((I \times \bar I) \cup (\mathbb R \setminus I)^2) = 1$: mass starting in $I$ stays in $\bar I$ and mass starting outside $I$ stays outside $I$. So $\pi|_{I \times \mathbb R}$ is a martingale plan from $\mu_I$ to $\nu_I$, whence $\mu_I \preceq_C \nu_I$ (Jensen's inequality for the conditional laws) and $\nu_I$ is concentrated on $\bar I$. For $x \notin I$, $y \mapsto |y - x|$ is affine on $\bar I$, so $u_{\nu_I}(x) = u_{\mu_I}(x)$ by equality of mass and barycenter. The same argument for $\mu|_J$ and the second marginal of $\pi|_{J \times \mathbb R}$, for each connected component $J$ of $\mathbb R \setminus I$ (which $\pi$ maps into $J$), and linearity of $\alpha \mapsto u_\alpha$, give $u_{\mu - \mu_I} = u_{\nu - \nu_I}$ on $I$, hence $u_{\nu_I} - u_{\mu_I} = u_\nu - u_\mu$ on $I$. So $u_{\nu_I}$ is determined by $\mu$ and $\nu$, and by uniqueness of the measure with a given potential function $\nu_I$ does not depend on $\pi$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A.1, Lemma A.6 and its proof.
