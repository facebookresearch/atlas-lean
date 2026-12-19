# Lipschitz bound for the supermarket drift

Fix a load $0<\lambda<1$ and an integer $d\ge2$. For an occupancy profile
$q\in Y$ put $q_0=1$. Write $F(q)$ for the right-hand side of the supermarket
mean-field equations, indexed by the positive levels:

$$
F_i(q)=\lambda(q_{i-1}^d-q_i^d)-(q_i-q_{i+1}),\qquad i\ge1.
$$

For every pair $p,q\in Y$ the drift satisfies

$$
\sum_{i\ge1}|F_i(q)-F_i(p)|\le (2+2d\lambda)\|q-p\|_1.
$$

## Depends on

- [Supermarket queueing model SQ(d) and mean-field tail ODEs](supermarket-queueing-model-sq-d.md)
- [Summable occupancy profiles for the supermarket model](summable-supermarket-occupancy-profiles.md)

## Proof depends on

- [Telescoping estimate for differences of powers in a normed ring](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-pow-sub-pow-le.md): the estimate for real coordinates in $[0,1]$ used in the last inequality of Lemma 4.

## Sources

- M. Mitzenmacher, [*The Power of Two Choices in Randomized Load Balancing*](https://www.eecs.harvard.edu/~michaelm/postscripts/tpds2001.pdf), *IEEE Transactions on Parallel and Distributed Systems* 12(10) (2001), §2.1, (1), p. 1096 (drift), §2.3, p. 1097 (standing restriction $d\ge2$), and Appendix, Lemma 4 and its proof, p. 1103 (bound on the sum of the absolute coordinate differences).
