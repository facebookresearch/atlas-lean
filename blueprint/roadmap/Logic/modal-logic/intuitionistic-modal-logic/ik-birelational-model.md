# IK birelational models

In the standard birelational semantics of IK, a frame is a nonempty set $W$ of worlds with an intuitionistic partial order $\le$ and a modal relation $R$. The frame satisfies both conditions below (all the universally quantified variables are worlds):

$$
\begin{aligned}
\text{(F1)}\quad &w\le w'\ \text{and}\ wRv\quad\Longrightarrow\quad \exists v'\ (w'Rv'\ \text{and}\ v\le v'),\\
\text{(F2)}\quad &wRv\ \text{and}\ v\le v'\quad\Longrightarrow\quad \exists w'\ (w\le w'\ \text{and}\ w'Rv').
\end{aligned}
$$

A model $M=(W,\le,R,V)$ adds a valuation $V$ assigning each letter an upset of $\le$. There is no distinguished exploding world. Use the [intuitionistic forcing clauses](../../propositional-logic/intuitionistic-propositional-logic/kripke-models-for-ipc.md) for atoms and propositional connectives (in particular, no world forces $\bot$), and use

$$
\begin{aligned}
M,w\Vdash\Box\varphi &\iff \forall u,v\ (w\le u\ \text{and}\ uRv\ \Longrightarrow\ M,v\Vdash\varphi),\\
M,w\Vdash\Diamond\varphi &\iff \exists v\ (wRv\ \text{and}\ M,v\Vdash\varphi).
\end{aligned}
$$

Condition (F1) ensures persistence for the existential diamond clause. Under (F1) this clause agrees with the universal-existential clause on intuitionistic extensions used in [CK models](ck-birelational-model.md); this does not identify the two model classes. In the standard IK semantics, $N_\Diamond$ and $C_\Diamond$ use the nowhere-forced bottom and the existential diamond, respectively. Condition (F2) is the condition used for $I_{\Diamond\Box}$, in addition to (F1). These conditions should not be read as the exact correspondences on arbitrary CK frames.

A model validates a formula if every world forces it.

## Depends on

- [Intuitionistic modal formulas](formula.md)
- [Kripke models for intuitionistic propositional logic](../../propositional-logic/intuitionistic-propositional-logic/kripke-models-for-ipc.md)

## Proof depends on

None.

## Sources

- A. K. Simpson, [*The Proof Theory and Semantics of Intuitionistic Modal Logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/Web/People/fp/courses/15816-s10/papers/Simpson94.pdf), PhD thesis, University of Edinburgh, 1994, §2.2, printed p. 22 (intuitionistic forcing); §3.3, printed pp. 49–52, clauses (3.3) and (3.5), the birelation model definition, (F1), (F2), Lemma 3.3.1 and Figure 3–6.
- G. Plotkin and C. Stirling, [*A Framework for Intuitionistic Modal Logics*](https://doi.org/10.1016/B978-0-934613-04-0.50032-6), TARK 1986, §1, pp. 400–403 (frame conditions 1 and 3, forcing, and the role of the conditions in validating the axioms).
