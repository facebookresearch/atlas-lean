# Submodular binary pairwise energies are minimized exactly by a minimum s-t cut

Energies of binary labels with submodular pairwise terms are minimized exactly by a minimum s–t cut in a network with nonnegative capacities, so MAP inference in attractive binary models is polynomial for rational data.

**Theorem (Greig–Porteous–Seheult; Kolmogorov–Zabih).** Let $E(x)=\sum_{i\in V}E_i(x_i)+\sum_{\{i,j\}\in\mathcal E}E_{ij}(x_i,x_j)$ with $V$ finite, $x\in\{0,1\}^V$ and one real pairwise term per unordered pair in $\mathcal E$, where each pairwise term is regular:

$$
E_{ij}(0,0)+E_{ij}(1,1)\le E_{ij}(0,1)+E_{ij}(1,0).
$$

Then there is a directed graph on $V\cup\{s,t\}$ with nonnegative capacities and a constant $c$ such that for every $x$, the cut $(\{s\}\cup\{i:x_i=0\},\{t\}\cup\{i:x_i=1\})$ has capacity $E(x)+c$. Hence a minimum $s$–$t$ cut gives a global minimizer of $E$, and when all energy values are rational a minimizer is computed in time polynomial in $|V|$, $|\mathcal E|$ and the bit length of the data. Conversely, if for some pair $\{i,j\}$ the term $E_{ij}$ is not regular, no such graph exists that represents $E$ for all choices of the unary terms.

## Expansion

Each regular pairwise term is rewritten as a constant plus unary terms plus a nonnegative multiple of $\mathbf 1\{x_i=0,x_j=1\}$, which is the capacity of the arc $i\to j$; unary terms become arcs from $s$ or to $t$. The max-flow min-cut theorem, the proof prerequisite for minimization, and a polynomial maximum-flow algorithm then compute a minimum cut; chain models can also be minimized by Viterbi decoding, which is related reading rather than a premise. Non-regular terms would require negative capacities. A good expansion adds pages for the reparametrization of a regular binary term, the cut–energy correspondence, the max-flow min-cut theorem and the representability converse.

## Depends on

- [Max flow is in P (Edmonds-Karp)](../../../../TheoryOfComputation/polynomial-time-problems/maximum-flow/max-flow-in-p.md)

## Proof depends on

- [Max flow is in P (Edmonds-Karp)](../../../../TheoryOfComputation/polynomial-time-problems/maximum-flow/max-flow-in-p.md)

## Sources

- V. Kolmogorov, R. Zabih, *What energy functions can be minimized via graph cuts?*, IEEE Transactions on Pattern Analysis and Machine Intelligence 26(2):147-159, 2004. Theorems 3.1 and 4.1. <https://doi.org/10.1109/TPAMI.2004.1262177>
- D. M. Greig, B. T. Porteous, A. H. Seheult, *Exact maximum a posteriori estimation for binary images*, Journal of the Royal Statistical Society Series B 51(2):271-279, 1989. Section 2. <https://doi.org/10.1111/j.2517-6161.1989.tb01764.x>
