# Strong bisimilarity is invariant under equivalent assertions

Work in a psi-calculus with valid parameters. Write $X\dot\sim_\Gamma Y$ if some relation on triples of an assertion and two agents contains $(\Gamma,X,Y)$ and has the following properties at every triple $(\Theta,U,V)$ it contains: the frames $\Theta\otimes\mathcal F(U)$ and $\Theta\otimes\mathcal F(V)$ entail the same conditions; the relation also contains $(\Theta,V,U)$ and $(\Theta\otimes\Delta,U,V)$ for every assertion $\Delta$; and each transition $\Theta\rhd U\xrightarrow{\alpha}U'$ whose action binds no name in the support of $\Theta$ or $V$ has a match $\Theta\rhd V\xrightarrow{\alpha}V'$ with $(\Theta,U',V')$ in the relation. The bound names of an output action are its extruded names; input and silent actions bind none.

If assertions $\Psi$ and $\Psi'$ entail exactly the same conditions and $P\dot\sim_\Psi Q$, then $P\dot\sim_{\Psi'}Q$.

## Depends on

- [Psi-calculi: parameters, requisites, frames and agents](psi-calculus-parameters-and-agents.md)
- [Labelled transition semantics of psi-calculus agents](labelled-transitions-of-psi-calculus-agents.md)

## Proof depends on

None.

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", Logical Methods in Computer Science 7(1:11) (2011), doi:10.2168/LMCS-7(1:11)2011, §5.1, Definition 5.1, p. 32; §5.2, Lemma 5.13, p. 37.
