# Kripke logical relations and PCF full abstraction

*Kripke logical relations of varying arity* characterize $\lambda$-definable elements in the standard continuous semantics of simply typed $\lambda$-calculi and yield a fully abstract extensional model of PCF by quotienting elements invariant under all sequentiality relations.

Fix a category (or poset) of worlds $\mathcal{W}$ together with an arity function assigning a set $A(w)$ to each world $w \in \mathcal{W}$. A *Kripke logical relation of varying arity* over a type frame $\{D^\tau\}$ assigns to each world $w$ and type $\tau$ a subset $R^\tau_w \subseteq (D^\tau)^{A(w)}$ that is:

1. **Monotone across worlds**: for every morphism $f : w \to w'$ in $\mathcal{W}$ (inducing reindexing along $A(f)$), reindexed tuples in $R^\tau_w$ land in $R^\tau_{w'}$;
2. **Logical at function types**: $(f_i)_{i \in A(w)} \in R^{\sigma \to \tau}_w$ iff for every morphism $u : w \to w'$ and $(x_j)_{j \in A(w')} \in R^\sigma_{w'}$, the pointwise application lies in $R^\tau_{w'}$.

By the Jung–Tiuryn definability theorem, an element of the full type hierarchy is $\lambda$-definable if and only if it is invariant under all Kripke logical relations of varying arity; restricting to Scott-closed *sequentiality relations* eliminates non-sequential elements such as parallel-or and produces a fully abstract denotational model of PCF.

## Depends on

- [Adequacy](../../../programming-language-semantics/pcf-and-computational-adequacy/adequacy.md)

## Proof depends on

- [Adequacy](../../../programming-language-semantics/pcf-and-computational-adequacy/adequacy.md)

## Sources

- A. Jung and J. Tiuryn, "A New Characterization of Lambda Definability", *Proceedings of TLCA 1993*, LNCS 664, Springer, 1993, pp. 245–257, [DOI 10.1007/BFb0037110](https://doi.org/10.1007/BFb0037110), Theorems 1 and 2.
- K. Sieber, "Reasoning about Sequential Functions via Logical Relations", in *Applications of Categories in Computer Science*, LMS Lecture Note Series 177, Cambridge University Press, 1992, pp. 258–269, [DOI 10.1017/CBO9780511525902.015](https://doi.org/10.1017/CBO9780511525902.015), Sections 2–4.
