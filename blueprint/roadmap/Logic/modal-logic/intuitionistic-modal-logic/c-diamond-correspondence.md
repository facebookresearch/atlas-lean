# Frame correspondence for diamond and disjunction

Let $F=(W,e,\le,R)$ be a CK frame. Write $R[u]=\{t\in W:uRt\}$ and $\downarrow S=\{t\in W:\exists s\in S\ (t\le s)\}$. Then $F$ validates every instance of $C_\Diamond$, the schema $\Diamond(\varphi\vee\psi)\to(\Diamond\varphi\vee\Diamond\psi)$, if and only if it has the following property:

> For all $x,y,z\in W$ with $x\le y$, $x\le z$, $e\notin R[y]$ and $e\notin R[z]$, there is a $w\in W$ with $x\le w$ and $R[w]\subseteq\downarrow R[y]\cap\downarrow R[z]$.

## Proof sketch

If both disjuncts in the consequent fail at $x$, take extensions $y,z$ witnessing the failure of the respective diamonds. Neither can see $e$ by $R$, since $e$ forces both formulas. The frame condition supplies a common witness $w$ above $x$: by persistence no $R$-successor of $w$ can force either disjunct of $\varphi\vee\psi$. Conversely, when the frame condition fails, take the valuations of two distinct letters to be $(W\setminus\downarrow R[y])\cup\{e\}$ and $(W\setminus\downarrow R[z])\cup\{e\}$. This gives the separating instance from Proposition V.7.

## Depends on

- [CK birelational models and frame validity](ck-birelational-model.md)
- [Hilbert derivability in IK, for the additional axiom schemata](ik-derivability.md)

## Proof depends on

None.

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, Lemma IV.2 and Proposition V.7; [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF pp. 4, 6–7.
