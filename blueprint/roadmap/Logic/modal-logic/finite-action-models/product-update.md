# Product update by an action model

Let $M=(W,(R_a)_{a\in I},V)$ be an epistemic model and $A=(E,(Q_a)_{a\in I},\operatorname{pre})$ an action model over a language with a satisfaction relation $M,v\models F$. The pointed action $(A,e)$ is executable at $(M,w)$ when $M,w\models\operatorname{pre}(e)$. An unpointed action model $A$ is executable in $M$ when some $f\in E$ is executable at some $v\in W$.

For $A$ executable in $M$, the product update $M[A]$ is the epistemic model with:

- worlds $W[A]=\{(v,f)\in W\times E : M,v\models\operatorname{pre}(f)\}$;
- relations $(v,f)R_a[A](u,g)$ exactly when $vR_au$ and $fQ_ag$;
- valuation at $(v,f)$ equal to the valuation at $v$ in $M$.

The executable pair witnesses $W[A]\ne\emptyset$. Executing $(A,e)$ at $(M,w)$ produces $(M[A],(w,e))$ when $M,w\models\operatorname{pre}(e)$; otherwise that pointed update is undefined, even if some other pair witnesses executability of $A$ in $M$.

## Depends on

- [Action models](action-model.md)
- [Epistemic models](../epistemic-logic/model.md)

## Proof depends on

None.

## Sources

- A. Baltag and B. Renne, [*Dynamic Epistemic Logic*, Fall 2026 edition, §3.1, “Product update”](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#AM-cons), [§3.3, “Executable events and action models”](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#LogiEpisActi) and [Appendix A, “Kripke model”](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-A-kripke.html#Def-Kripke): pointed update, executability and nonempty world domains.
- J. van Benthem, J. van Eijck and B. Kooi, “Logics of communication and change”, *Information and Computation* 204(11), 1620–1662 (2006), [version of record](https://pure.rug.nl/ws/portalfiles/portal/6701222/sdarticle.pdf), §4.1, Definitions 32–33 and the paragraph after Definition 33, p. 1643: product update with inherited valuations in the identity-substitution case.
