# Circle-invariant refinement of higher trace

For $n\geq1$ and a symmetric monoidal $(\infty,n)$-category $C$, the symmetric
monoidal $(\infty,n-1)$-functor $\operatorname{Tr}:\operatorname{Aut}(C)\to\Omega C$
admits a canonical coherent circle-invariant refinement natural in $C$.
Here $\operatorname{Aut}(C)$ is the part of the higher endomorphism category
whose designated endomorphisms are equivalences, with the action induced by
translation of the walking circle; the target has the trivial action.
The pair $(X,\mathrm{id}_X)$ of a dualizable object and its identity is a
coherent fixed point, so $\operatorname{Tr}(\mathrm{id}_X)$ has the resulting
coherent circle action.

## Proof sketch

The free rigid walking circle $W$ has universal trace $z\in\Omega W$. Its
circle-stable component is contractible by the labelled one-bordism calculation.
Taking its homotopy fixed points gives a lift of $z$ with contractible space of
choices. Apply homotopy fixed points to the equivariant oplax evaluation map
$\Omega W\to\operatorname{Map}^{\otimes}(\operatorname{Aut},\Omega)$ to obtain
a coherent lift of the higher trace. The contractibility assertion is about the
universal component and its lifts, not a claim about all coherent lifts in the
target mapping space. Identity endomorphisms come from constant maps out of the
walking circle and are fixed coherently under precomposition.

## Depends on

- [Functorial symmetric monoidal higher trace](functorial-higher-trace.md)
- [The rigid walking automorphism and its universal trace](universal-circle-traces/walking-automorphism.md)
- [Coherent infinity-group actions on spaces](universal-circle-traces/coherent-actions-and-source-models/coherent-group-action-on-space.md)

## Proof depends on

- [The universal walking-automorphism trace component is contractible](universal-circle-traces/universal-trace-component.md)
- [Invariant refinements of a contractible coherent group-space component](universal-circle-traces/invariant-component-lift.md)
- [Oplax evaluation supplies the full higher universal trace map](universal-circle-traces/coherent-actions-and-source-models/full-higher-oplax-evaluation-bridge.md)

## Sources

- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), [DOI](https://doi.org/10.1016/j.aim.2017.01.008), [author edition](https://arxiv.org/pdf/1511.03589v3), Theorem 1.8, Definition 2.13, Theorem 2.14 and its proof (2.15), and Remark 2.17.
