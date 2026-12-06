# The walking circle action preserves the universal trace component

The translation action of $S^1=B\mathbb Z$ on itself induces a coherent
action on $\Omega\mathrm{Fr}^{\mathrm{rig}}(S^1)$, preserving the component of
the universal trace $z$. For translation $\tau_a(t)=t+a$, precomposition on a
functor out of the walking circle sends it to its composite with $\tau_a$,
or with $\mathrm{Fr}^{\mathrm{rig}}(\tau_a)$ for a functor out of the free rigid
category. Precomposition can be written as a right action; converting a right
action to a left action uses inversion. The action on the transformation space
is the one induced by precomposition on the source and the trivial target action.

## Proof sketch

Apply $\mathrm{Fr}^{\mathrm{rig}}$ and then $\Omega$ to the translation
diagram $BS^1\to\mathcal S$. All the structure maps of the diagram are retained.
Evaluation is compatible with the two action descriptions: evaluating a functor
precomposed by $\mathrm{Fr}^{\mathrm{rig}}(\tau_a)$ at $z$ evaluates the original
functor at the translate of $z$. The action on the discrete set of components
factors through $\pi_0(S^1)=1$, hence each component is stable. Pulling the action
diagram back along the point of its discrete component diagram corresponding
to $z$ gives the coherent action on that component. This is not the same action as
reparametrization of a bordism: translation of its label is postcomposition, and
reparametrization of its domain is precomposition.

## Depends on

- [Coherent infinity-group actions on spaces](coherent-group-action-on-space.md)
- [Accessible dualizable-object functors and free rigid adjoints](free-rigid-accessible-adjoint-application.md)
- [The rigid walking automorphism and its universal trace](../walking-automorphism.md)

## Expansion

Separate the translation diagram, its transport by free rigidification and
looping, and the restriction to the stable component. Track precomposition
and the induced action on natural transformations with the same convention.

## Sources

- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), [DOI](https://doi.org/10.1016/j.aim.2017.01.008), [author edition](https://arxiv.org/pdf/1511.03589v3), §2.3, Definition 2.13 and Theorem 2.14 proof, pp. 13–14.
- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, [DOI](https://doi.org/10.1007/s00029-014-0158-6), [author edition](https://arxiv.org/pdf/0903.3292v2), §2.3, proof of Corollary 2.19, p. 43.
