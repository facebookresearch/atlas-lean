# Kripke logical relations and PCF full abstraction

*Kripke logical relations of varying arity* characterize the $\lambda$-definable elements of the full type hierarchy of the simply typed $\lambda$-calculus. In a separate construction on continuous functions, relations of this kind also single out the sequential elements and give the fully abstract model of PCF; that theorem is cited below, not proved here.

Fix a category (or poset) of worlds $\mathcal{W}$ together with a contravariant arity functor $A$, which assigns a set $A(w)$ to each world $w \in \mathcal{W}$ and a map $A(f) : A(w') \to A(w)$ to each morphism $f : w \to w'$. A *Kripke logical relation of varying arity* over a type frame $\{D^\tau\}$ assigns to each world $w$ and type $\tau$ a subset $R^\tau_w \subseteq (D^\tau)^{A(w)}$ that is:

1. **Monotone across worlds**: for every morphism $f : w \to w'$ in $\mathcal{W}$ and every tuple $(x_i)_{i \in A(w)} \in R^\tau_w$, the tuple $(x_{A(f)(j)})_{j \in A(w')}$, precomposed with $A(f)$, lies in $R^\tau_{w'}$;
2. **Logical at function types**: $(f_i)_{i \in A(w)} \in R^{\sigma \to \tau}_w$ iff for every morphism $u : w \to w'$ and $(x_j)_{j \in A(w')} \in R^\sigma_{w'}$, the tuple $(f_{A(u)(j)}(x_j))_{j \in A(w')}$ lies in $R^\tau_{w'}$.

Call an element $d \in D^\tau$ *invariant* under such a relation if for every world $w$ the constant tuple with value $d$ lies in $R^\tau_w$. By the Jung–Tiuryn definability theorem, an element of the full type hierarchy is $\lambda$-definable if and only if it is invariant under all Kripke logical relations of varying arity. In the presence of constants it is definable from them if and only if it is invariant under all those relations under which every constant is invariant.

For PCF the setting is different: the continuous function spaces take the place of the full type hierarchy, and invariance under *sequentiality relations* excludes non-sequential elements such as parallel-or. Let $\{D^\tau\}$ now be the standard model of PCF, Scott-continuous functions over the flat domain of natural numbers, and let all sets $A(w)$ be finite. A sequentiality relation on the tuples $(x_i)_{i \in A(w)}$ of elements of the base type is an intersection of relations

$$S_{I,J} = \{(x_i)_{i \in A(w)} : x_i = \bot \text{ for some } i \in I, \text{ or } x_i = x_j \text{ for all } i, j \in J\}, \qquad I \subseteq J \subseteq A(w).$$

The constants of PCF, fixed-point operators included, are invariant under a Kripke logical relation of varying arity over $\{D^\tau\}$ exactly when all its relations $R_w$ at the base type are sequentiality relations. Call an element of $D^\tau$ *sequential* if it is invariant under all these Kripke logical relations.

**Theorem (O'Hearn and Riecke, cited, not proved here).** Every sequential element is the supremum of a directed set of PCF-definable elements. Consider the logical relation on the sequential elements that is equality at the base type, so that two sequential functions are related when they send related sequential arguments to related results. The quotient of the sequential elements by this relation is the fully abstract model of PCF.

Sieber had shown full abstraction before for closed terms of types of order at most three, using ordinary logical relations of arbitrary finite arity: each relation has one fixed arity in place of the varying sets $A(w)$, but there is no common finite bound for these arities.

## Depends on

- [Adequacy](../../../programming-language-semantics/pcf-and-computational-adequacy/adequacy.md)

## Proof depends on

- [Adequacy](../../../programming-language-semantics/pcf-and-computational-adequacy/adequacy.md)

## Sources

- P. W. O'Hearn and J. G. Riecke, "Kripke Logical Relations and PCF", *Information and Computation* 120(1), 1995, pp. 107–116, [DOI 10.1006/inco.1995.1103](https://doi.org/10.1006/inco.1995.1103), abstract (full abstraction at all types; Sieber's result up to third-order types).
- U. de'Liguoro, "PCF Definability via Kripke Logical Relations (after O'Hearn and Riecke)", report LIENS-96-7, École Normale Supérieure, Paris, 1996, [PDF](https://www.di.ens.fr/reports/1996/liens-96-7.A4.pdf), Definitions 2.3, 4.1 and 4.2, Theorems 2.4 and 2.5, Proposition 4.3, Theorems 4.7 and 4.9, for the theorem in the form given here.
- A. Jung and J. Tiuryn, "A New Characterization of Lambda Definability", *Proceedings of TLCA 1993*, LNCS 664, Springer, 1993, pp. 245–257, [DOI 10.1007/BFb0037110](https://doi.org/10.1007/BFb0037110), Theorems 1 and 2.
- K. Sieber, "Reasoning about Sequential Functions via Logical Relations", in *Applications of Categories in Computer Science*, LMS Lecture Note Series 177, Cambridge University Press, 1992, pp. 258–269, [DOI 10.1017/CBO9780511525902.015](https://doi.org/10.1017/CBO9780511525902.015), Sections 2–4.
