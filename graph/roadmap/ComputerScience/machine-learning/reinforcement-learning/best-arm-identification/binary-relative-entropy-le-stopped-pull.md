# Information bound for a bounded stopped bandit experiment

Fix a randomized sampling
policy and two stochastic bandits $\nu=(\nu_a)$ and $\nu'=(\nu'_a)$ on the same $k>0$ arms,
and let $\mathbb P_\nu$ and $\mathbb P_{\nu'}$ be the laws of the infinite arm–reward sequence
under that policy. Let $\tau$ be a stopping time for the arm–reward observation filtration with
$\tau\le n$ on every path, for a natural number $n$, and let $N_a(\tau)$ be the number of pulls
of arm $a$ in the first $\tau$ rounds. Then every event $E$ observable at $\tau$ satisfies
$d(\mathbb P_\nu(E),\mathbb P_{\nu'}(E))\le\sum_a\mathbb E_\nu[N_a(\tau)]\,D(\nu_a\Vert\nu'_a)$.
Here $d(x,y)$ is the relative entropy of the Bernoulli law of mean $x$ to that of mean $y$, and
$D$ is relative entropy; both are in nats, may be $+\infty$, and $0\cdot\infty=0$.

## Sources

- E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Lemma 1, p. 7, [publisher PDF](https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf). The source assumes mutually absolutely continuous arm laws and permits almost surely finite stopping times.
- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020), Exercise 15.7 (authors' online edition, p. 205) states the measurable-output form in a finite-horizon experiment. DOI: 10.1017/9781108571401; [author PDF](https://tor-lattimore.com/downloads/book/book.pdf).
