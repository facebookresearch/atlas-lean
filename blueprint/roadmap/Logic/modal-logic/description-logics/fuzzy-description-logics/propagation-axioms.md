# Propagation axioms copy a concept's value along role edges of degree 1

Fix a continuous t-norm $\otimes$ with residuum $\Rightarrow$ interpreting $*$-ALE. For $*$-ALE concepts $C$, $D$ and a role name $r$, write $\langle C \overset{r}{\rightsquigarrow} D \rangle$ for the pair of general concept inclusions $\langle C \sqsubseteq \forall r.D \geq 1 \rangle$ and $\langle \exists r.D \sqsubseteq C \geq 1 \rangle$. Let $\mathcal{I}$ be an interpretation.

1. If $\mathcal{I}$ satisfies $\langle C \overset{r}{\rightsquigarrow} D \rangle$, then $C^{\mathcal{I}}(\delta) = D^{\mathcal{I}}(\gamma)$ for all $\delta, \gamma \in \Delta^{\mathcal{I}}$ with $r^{\mathcal{I}}(\delta, \gamma) = 1$.
2. If $r^{\mathcal{I}}(\delta, \gamma) \in \{0, 1\}$ for all $\delta, \gamma \in \Delta^{\mathcal{I}}$, and $r^{\mathcal{I}}(\delta, \gamma) = 1$ implies $C^{\mathcal{I}}(\delta) = D^{\mathcal{I}}(\gamma)$, then $\mathcal{I}$ satisfies $\langle C \overset{r}{\rightsquigarrow} D \rangle$.

## Depends on

- [Fuzzy description logic with residuated implication](fuzzy-dl-with-residuated-implication.md)

## Proof depends on

- [When the residuum of a continuous t-norm equals 1, and its values for first argument 0 or 1](residuum-order-and-constants.md)

## Sources

- F. Baader and R. Peñaloza, "On the undecidability of fuzzy description logics with GCIs and product t-norm", in *Frontiers of Combining Systems (FroCoS 2011)*, Lecture Notes in Computer Science 6989, Springer, 2011, pp. 55–70, doi:[10.1007/978-3-642-24364-6_5](https://doi.org/10.1007/978-3-642-24364-6_5); read in the [authors' copy](https://ddll.inf.tu-dresden.de/w/images/a/a5/BaPe-FroCoS11.pdf), whose sixteen unnumbered pages are cited in order: Section 3, the abbreviation $\langle C \overset{r}{\rightsquigarrow} D \rangle$ and the argument following it (p. 8).
