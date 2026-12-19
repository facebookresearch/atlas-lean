# Selection diagrams for two populations

Let a source population $\Pi$ and a target population $\Pi^*$ share an acyclic causal diagram $G$.
For each observed variable $V_i$, the structural equation has the form
$V_i=f_i(\mathrm{pa}_i,U_i)$ in the source and $V_i=f_i^*(\mathrm{pa}_i,U_i)$ in the target.
Here $\mathrm{pa}_i$ denotes the values of the endogenous parents of $V_i$ and $U_i$
its background inputs. The background variables have a joint law in each population.
The diagram records the arrows from parents to children; a latent common cause can be
shown by a bidirected edge between its children.

The **selection diagram** $D$ retains $G$ and adds an exogenous selection variable
$S_i$ with an arrow $S_i\to V_i$ wherever the function at $V_i$ or the law of $U_i$
may differ between populations. Without such an arrow the local mechanism is invariant.
Write $S$ for the set of these selection variables. The two populations are required to
be the two settings $S=s$ and $S=s^*$ of one common causal model compatible with $D$, in
which the selection variables are exogenous; the source and target laws, and their
versions under every intervention, are the laws of this model conditional on the
respective setting of $S$. A latent common cause whose law may change is therefore kept as
an explicit node with its own selection arrow. Apart from what the selection arrows mark,
the joint law of the background inputs, including their dependence, is the same in both
populations.

## Depends on

- [Finite recursive structural causal model](structural-causal-models-and-counterfactuals/finite-scm.md)
- [Acyclic directed mixed graph](../causal-inference/latent-projection-and-c-components/admg.md)

## Proof depends on

None.

## Sources

- J. Pearl, [*The Do-Calculus Revisited*](https://arxiv.org/pdf/1210.4852), UAI 2012 keynote, §§1.1 and 3, Definitions 1 and 3 (structural equations, arrows and selection variables).
- J. Pearl and E. Bareinboim, [*Transportability of Causal and Statistical Relations: A Formal Approach*](https://cdn.aaai.org/ojs/7861/7861-13-11389-1-2-20201228.pdf), AAAI 2011, p. 249, Selection Diagrams and Selection Variables, including footnote 2 (population settings and invariance).
- J. Pearl and E. Bareinboim, [*External Validity: From Do-Calculus to Transportability Across Populations*](https://arxiv.org/pdf/1503.01603v1), Statistical Science 2014, electronic reprint, §§2.2 and 4.1, Definitions 1 and 4, Figure 4 and footnote 16 (background inputs, latent causes and possible changes of mechanism).
