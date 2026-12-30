# Leading-order sampling probability for three observed alleles under reversible mutation

Consider Kingman's coalescent with a $K$-allele recurrent mutation model: mutations occur at population-scaled rate $\theta/2$ per lineage, and a mutation turns allele $j$ into allele $i$ with probability $P_{ji}$, where $\mathbf P$ is ergodic with stationary distribution $\pi$. For a sample configuration $\mathbf n = (n_1,\dots,n_K)$ of size $n = |\mathbf n|$, let $q(\mathbf n)$ be the stationary probability of any fixed ordered sample with that configuration. It is the unique solution of

$$n(n-1+\theta)\,q(\mathbf n) = \sum_i n_i(n_i-1)\,q(\mathbf n - \mathbf e_i) + \theta\sum_{i,j} P_{ji}\,n_i\,q(\mathbf n - \mathbf e_i + \mathbf e_j), \qquad q(\mathbf e_i) = \pi_i.$$

Let $\mathcal O = \{i : n_i > 0\}$ be the set of observed alleles and $O = |\mathcal O|$. If $\mathbf P$ restricted to $\mathcal O$ is irreducible, then

$$q(\mathbf n) = \theta^{O-1}\,\tilde q(\mathbf n) + O(\theta^{O}), \qquad \Lambda(\mathbf n) := \frac{\prod_{i\in\mathcal O}(n_i - 1)!}{(n-1)!},$$

where $\tilde q(\mathbf n)$ depends on $\mathbf P$ but not on $\theta$; as $\theta \to 0$, only genealogies with exactly $O - 1$ mutations contribute to the coefficient of $\theta^{O-1}$.

**Theorem.** If $O = 3$ with observed alleles $a,b,c$ and $\mathbf P$ is reversible ($\pi_i P_{ij} = \pi_j P_{ji}$) and irreducible on $\mathcal O$, then

$$\tilde q(\mathbf n) = \Lambda(\mathbf n)\Big(\frac{n_a}{n}\pi_a P_{ab}P_{ac} + \frac{n_b}{n}\pi_b P_{ba}P_{bc} + \frac{n_c}{n}\pi_c P_{ca}P_{cb}\Big).$$

## Depends on

- [Time to the most recent common ancestor under Kingman's coalescent](../../../kingman-s-coalescent-and-watterson-s-estimator/tmrca.md)
- [Holding times of Kingman's coalescent](../../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)

## Proof depends on

- [The Griffiths–Tavaré sampling recursion](../coalescent-likelihood-and-computation/coalescent-sampling-recursion.md)
- [Optional stopping for submartingales at a bounded stopping time](../../../../../Probability/martingales/optional-stopping-theorem/bounded-optional-stopping.md)

## Remarks

The source's claims beyond the statement above.

For $O = 3$ with arbitrary irreducible $\mathbf P$, and for $O = 4$ with reversible irreducible $\mathbf P$, $\tilde q(\mathbf n)$ is again $\Lambda(\mathbf n)$ times an explicit finite combination of products $\pi_i P_{ij}P_{ik}\cdots$ with rational coefficients in the $n_i$ and harmonic numbers $H_n - H_{m}$. The formula above, known earlier for mutation that is parent-independent on $\mathcal O$, thus holds for reversible $\mathbf P$ when $O \le 3$; for $O = 4$ it fails unless $\mathbf P$ is parent-independent on $\mathcal O$. (Section 3, Theorems 2 and 4; Section 1.)

## Sources

- Anand Bhaskar, John A. Kamm, Yun S. Song, "Approximate sampling formulae for general finite-alleles models of mutation", *Advances in Applied Probability* 44 (2012), 408–428, <https://doi.org/10.1239/aap/1339878718>; preprint arXiv:1109.2386, <https://doi.org/10.48550/arXiv.1109.2386>. Numbering of the arXiv version: Section 2 (model, recursion, expansion, $\Lambda$), Section 3 (Corollary 3; Theorems 2 and 4 for the remarks), Section 1 (the parent-independent comparison).
