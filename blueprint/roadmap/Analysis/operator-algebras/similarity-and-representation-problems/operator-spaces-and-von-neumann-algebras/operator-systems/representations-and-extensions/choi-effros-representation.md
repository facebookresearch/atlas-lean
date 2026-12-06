# Choi–Effros representation theorem

Every abstract operator system $(V,(C_n),e)$ admits a unital complete order isomorphism
onto a concrete self-adjoint linear subspace of $B(H)$ containing the identity, for a
complex Hilbert space $H$. Conversely every such concrete subspace, with inherited
matrix cones, is an abstract operator system.

## Proof sketch

For each nonpositive self-adjoint matrix choose a separating positive matrix functional.
Convert it to a CP map into a finite matrix algebra, restrict to the support of
h=phi(1), and normalize by h^(-1/2) to obtain a UCP map; the nonpositive witness remains
nonpositive on a weighted vector. The direct sum of all such matrix maps is unital and
reflects every matrix cone, hence is a complete order embedding into B(H). The zero
system uses the empty Hilbert sum. Positivity bounds by the order unit make the support
restriction well defined. This is the explicit order-unit/matrix-functional route, not
an appeal to an unexpanded representation theorem.

## Depends on

- [Abstract operator systems](../matrix-order-and-positive-maps/abstract-operator-system.md)
- [Complete order embeddings](../matrix-order-and-positive-maps/complete-order-embedding.md)
- [Concrete operator system](../../../../completely-positive-maps/concrete-operator-system.md)

## Proof depends on

- [States separate the matrix positive cones](../matrix-order-and-positive-maps/matrix-cone-state-separation.md)
- [Positive matrix functionals and finite-target CP maps](../matrix-order-and-positive-maps/positive-matrix-functional-cp-correspondence.md)

## Sources

- Ali S. Kavruk, Vern I. Paulsen, Ivan G. Todorov and Mark Tomforde, Quotients, exactness, and nuclearity in the operator system category, Advances in Mathematics 235 (2013), 321–360, DOI 10.1016/j.aim.2012.05.025; arXiv:1008.2811 1008.2811v2 fixed author version — [checked edition](https://arxiv.org/pdf/1008.2811v2), Theorem 2.4, author pp. 3–4.
- Vern I. Paulsen and Mark Tomforde, Vector spaces with an order unit, Indiana University Mathematics Journal 58 (2009), 1319–1360, DOI 10.1512/iumj.2009.58.3518; arXiv:0712.2613v4 — [checked edition](https://arxiv.org/pdf/0712.2613v4), Corollary 2.15, Theorem 2.17 and Proposition 3.13.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.6.9.11 finite-target matrix-functional correspondence.
