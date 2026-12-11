# Change of measure at a bandit stopping time

Fix a randomized sampling
policy and two stochastic bandits $\nu=(\nu_a)$ and $\nu'=(\nu'_a)$ on the same $k>0$ arms,
and let $\mathbb P_\nu$ and $\mathbb P_{\nu'}$ be the laws of the infinite arm–reward sequence
under that policy. Let $\tau$ be a stopping time for the arm–reward observation filtration,
finite almost surely under both $\mathbb P_\nu$ and $\mathbb P_{\nu'}$, and let $N_a(\tau)$ be the
number of pulls of arm $a$ in the first $\tau$ rounds. Then every event $E$ observable at $\tau$
satisfies
$d(\mathbb P_\nu(E),\mathbb P_{\nu'}(E))\le\sum_a\mathbb E_\nu[N_a(\tau)]\,D(\nu_a\Vert\nu'_a)$.
Here $d(x,y)$ is the relative entropy of the Bernoulli law of mean $x$ to that of mean $y$, and
$D$ is relative entropy; both are in nats, may be $+\infty$, and $0\cdot\infty=0$.

## Sources

- E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Lemma 1, p. 7, [publisher PDF](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf). The source assumes mutually absolutely continuous arm laws and permits almost surely finite stopping times.
