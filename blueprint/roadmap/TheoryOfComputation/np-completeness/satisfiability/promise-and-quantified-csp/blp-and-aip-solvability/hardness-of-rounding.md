# Families of relaxation rounding problems are TFNP-hard

For a template solved by $\mathcal Q$, the rounding problem $\mathrm{sPCSP}_{\mathcal Q}(\mathbb A,\mathbb B)$ takes a finite instance $\mathbb I$ **accepted by** $\mathcal Q$ and asks for a homomorphism $\mathbb I\to\mathbb B$. Its promise is acceptance, not the stronger condition $\mathbb I\to\mathbb A$.

Fix one of the pairs

$$
(\mathcal Q,k)=(\mathrm{AIP},4),\quad(\mathrm{BLP},5),\quad\text{or}\quad(\mathrm{BLP+AIP},5).
$$

For every total NP search problem $\Lambda$ there is a template $(\mathbb A,\mathbb B)\in\mathcal S^{\mathcal Q}_k$ such that $\Lambda$ many-one reduces in polynomial time to $\mathrm{sPCSP}_{\mathcal Q}(\mathbb A,\mathbb B)$. The reduction builds an accepted instance and recovers a solution to the original input from **any** homomorphism returned. For AIP and BLP the same assertion holds with $k=2$ when $\Lambda$ ranges only over tally TFNP (unary inputs).

These are hardness statements about *families*: the template may depend on $\Lambda$. They do not give one TFNP-complete template or separate decision PCSP from ordinary search PCSP.

## Expansion

For full TFNP, link the super-grid search reduction of Proposition 5.2(1) and the polynomial-size minor conditions that encode its instances (Theorem 8.6 and §§9.1–9.3). For unary inputs, replace the super-grid by the quadrant and use Proposition 4.2(1). In each case verify the map back from a satisfying assignment to a search witness.

## Depends on

- [Relaxation algorithms and the templates they solve](relaxation-solvability.md)
- [The class TFNP](../../../../complexity-classes/total-search-problems/tfnp.md)

## Proof depends on

- [The minion characterization of relaxation solvability](minion-characterization.md)
- [Representing bounded-arity minors by a promise template](bounded-arity-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Theorem 1.1 (informal), §2 (search reductions), Theorems 3.1(1–2), 3.2(1–2) and 3.3(1), and §10.
