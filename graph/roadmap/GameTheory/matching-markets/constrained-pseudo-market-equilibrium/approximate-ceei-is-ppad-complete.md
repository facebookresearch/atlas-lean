# Othman–Papadimitriou–Rubinstein: approximate CEEI is PPAD-complete

For course allocation with preferences given as explicit ordered lists of permissible bundles, computing the approximate competitive equilibrium from equal incomes that Budish's theorem guarantees is PPAD-complete for some polynomially small budget spread, and deciding whether a constant-factor smaller clearing error is achievable is NP-hard.

**Theorem (Othman, Papadimitriou and Rubinstein, 2016).** An instance has $M$ courses with integer capacities $q_j$ and $N$ students; each student $i$ has a set $\Psi_i$ of permissible bundles of courses, each of size at most $k$, and a strict ordering of $\Psi_i$, given as an explicit ordered list of all permissible bundles she prefers to the empty bundle (so the total number of listed bundles is polynomial in the input size). A solution consists of prices $p^*\ge0$, allocations $x_i^*\in\Psi_i\cup\{\emptyset\}$ and budgets $b^*$ with: each $x_i^*$ the most preferred bundle of $\Psi_i$ costing at most $b_i^*$ (the empty bundle if none is affordable); clearing error $\|z\|_2\le\alpha$, where $z_j=\sum_i x_{ij}-q_j$ if $p_j>0$ and $z_j=\max\{\sum_i x_{ij}-q_j,0\}$ if $p_j=0$; and $b_i^*\in[1,1+\beta]$ for every $i$. This is an $(\alpha,\beta)$-CEEI; let $\sigma=\min\{2k,M\}$.

1. For every $\beta>0$, computing a $(\sqrt{\sigma M}/2,\beta)$-CEEI, whose existence is Budish's theorem, is in PPAD; more generally, given any $\beta,\varepsilon>0$ and target budgets in $[1,1+\beta]^N$, computing such a CEEI with budgets within $\varepsilon$ of the targets is in PPAD.
2. Computing a $(\sqrt{kM}/2,\beta)$-CEEI is PPAD-complete for some polynomially small $\beta>0$. Hardness is by reduction from the problem of $\epsilon$-approximately satisfying a generalized circuit, PPAD-complete for $\epsilon$ inverse-polynomial in the circuit size, with $\epsilon=\beta/2$ and a clearing-error parameter $\alpha=\Theta(N/M)$, which can be made larger than $\sqrt{kM}/2$ by increasing $N$.
3. It is NP-hard to distinguish economies that have an exact CEEI from economies that have no $(\alpha,\beta)$-CEEI with $\alpha$ of order $\sqrt{N+M}$, for any $0\le\beta<1$. The reduction uses a constant bundle size $k$, so finding a CEEI whose clearing error is smaller than Budish's bound by a constant factor is NP-hard.

## Expansion

Membership follows Budish's existence proof step by step: the general-position taxes and budget perturbations, which Budish chooses at random, are found deterministically in polynomial time; the convexified tâtonnement fixed point is an instance of a PPAD fixed-point problem; and the final step from the fixed point to nearby prices whose clearing error is at most $\sqrt{\sigma M}/2$, randomized in Budish's proof, is derandomized by conditional expectations in polynomial time. The explicit preference lists make each student's demand at given prices and budget computable in polynomial time. Hardness builds gadgets of courses, students, capacities and preferences for each gate type (halving, constant, sum, difference, comparison, Boolean gates), with the price of an output course approximately equal to the gate function of the input prices in every approximate CEEI. Course-size amplification makes the clearing error of each gadget negligible relative to its course sizes. The NP-hardness of part 3 is a separate gap reduction from 3SAT-5 with perfect completeness, with one gadget per variable and per clause.

Key unstated prerequisites needed before this node is ready for formalization:

- the class PPAD, total search problems and polynomial-time reductions between them
- generalized circuits and the PPAD-completeness of their inverse-polynomial approximate satisfaction (Chen, Deng and Teng)
- Budish's existence theorem and the steps of its proof
- input encoding: explicit ordered lists of permissible bundles and integer capacities

## Depends on

- [Budish: existence of approximate competitive equilibrium from equal incomes](budish-approximate-ceei.md)

## Proof depends on

- [Budish: existence of approximate competitive equilibrium from equal incomes](budish-approximate-ceei.md)

## Sources

- Abraham Othman, Christos Papadimitriou and Aviad Rubinstein, "The complexity of fairness through equilibrium", ACM Transactions on Economics and Computation 4(4), 2016, Article 20, pp. 1–19, [https://doi.org/10.1145/2956583](https://doi.org/10.1145/2956583) (main results, stated in the abstract).
- Abraham Othman, Christos Papadimitriou and Aviad Rubinstein, "The complexity of fairness through equilibrium", preprint, [https://arxiv.org/abs/1312.6249v3](https://arxiv.org/abs/1312.6249v3) ( Definitions 1–5, Theorems 2 and 3, Appendix A with Remarks 1 and 2).
