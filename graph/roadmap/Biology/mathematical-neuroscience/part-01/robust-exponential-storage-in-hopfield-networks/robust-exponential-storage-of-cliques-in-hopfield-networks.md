# Robust exponential storage of cliques in Hopfield networks

**Hopfield network.** On states $x \in \{0,1\}^n$ take a real symmetric weight matrix $W$ with zero diagonal and thresholds $\theta \in \mathbb{R}^n$, with energy $E_x = -\tfrac12 x^\top W x + \theta^\top x$. The asynchronous dynamics runs through the neurons in a fixed order (a fair schedule), replacing $x_e$ by $1$ if $\sum_{f\neq e} W_{ef}x_f > \theta_e$ and by $0$ otherwise (a tie sets the state to $0$). With $I_e = \sum_f W_{ef}x_f$, each update changes energy by $\Delta E_e = -\Delta x_e\,(I_e - \theta_e) \le 0$, and zero-change flips can only go from $1$ to $0$, so every initial state converges in finitely many steps to a fixed point (attractor).

**Robustness.** For $p \in [0,\tfrac12]$ the $p$-corruption $x^{p}$ of $x$ flips each bit independently with probability $p$. An attractor $x^*$ is $(1-\varepsilon)$-tolerant to $p$-corruption if one parallel update started at $(x^*)^{p}$, which applies the rule above to every neuron at once, gives $x^*$ with probability at least $1-\varepsilon$; $\alpha(X,\varepsilon)$ is the largest $p$ that every state of $X$ tolerates in this sense. A sequence of networks $H_n$ storing $X_n$ has robustness index

$$\alpha = \lim_{\varepsilon \to 0^+} \lim_{n \to \infty} \inf\{\alpha(X_n,\varepsilon), \alpha(X_{n+1},\varepsilon), \dots\} \;\le\; \tfrac12 .$$

The source defines tolerance by recovery under the dynamics, which it describes as the asynchronous sweep above, but its proofs of Theorems 1 and 2 (Sect. 3 and Sect. 5) show recovery by a single parallel update; it does not prove recovery under every fair schedule.

**Clique networks.** Let $n = \binom{v}{2}$, one neuron per edge of the complete graph on $v$ vertices, so states are graphs; a $k$-clique is the graph of all edges among $k$ vertices. In the three-parameter family, $W_{ef} = x$ if edges $e,f$ share one vertex, $W_{ef} = y$ if they are disjoint, and $\theta_e = z$; the energy of a graph $G$ is

$$E_G = -x\,S_1(G) - y\,S_0(G) + z\,\#E(G),$$

with $S_1, S_0$ the numbers of edge pairs of $G$ sharing exactly one, respectively no, vertex.

**Theorem (robust exponential storage).** Take $v = 2k$, $y=0$, $z=1$, and for a fixed $p<\tfrac12$

$$x = \frac{3+2p}{4k(1+2p)} .$$

Then a $p$-corrupted $k$-clique is restored with probability tending to $1$ as $k \to \infty$, in a single parallel update, so for fixed $p$ the family has robustness index at least $p$. Taking $p(k)=\tfrac12-k^{\delta-1/2}$ for sufficiently large $k$ for some $0 < \delta < \tfrac12$ in $x$ gives Hopfield networks on $n=\binom{2k}{2}$ neurons that robustly store all

$$\binom{2k}{k} \sim \frac{2^{\sqrt{2n}+\frac34}}{n^{1/4}\sqrt{\pi}}$$

$k$-cliques with the maximal robustness index $\alpha = \tfrac12$. The source prints the exponent as $\sqrt{2n}+\tfrac14$; since $n = k(2k-1)$ gives $2k = \tfrac12 + \sqrt{2n} + o(1)$, Stirling's $\binom{2k}{k}\sim 4^k/\sqrt{\pi k}$ gives $\tfrac34$, and the printed form is off by the factor $\sqrt2$.

**Minimum probability flow.** For training patterns $X$ the probability-flow objective is

$$K(W,\theta) = \frac{1}{|X|}\sum_{x\in X}\sum_{x' \in N(x)} \exp\Bigl(\frac{E_x - E_{x'}}{2}\Bigr).$$

Here $N(x)$ is the set of states at Hamming distance one from $x$. The objective is convex in $(W,\theta)$, and can be made arbitrarily small over symmetric weights and thresholds exactly when some such network makes every state in $X$ an attractor. For all $k$-cliques on $v=2k-2$ vertices, with $k\ge4$, restrict to $(x,0,z)$ and fix $z>0$. Then the unique minimiser in $x$ is $2z/(3k-5)$. The sparse family gives parallel recovery with probability tending to one for every fixed $p<1/4$.

Equation (8) gives the local one-neuron contribution to the learning rule: $\Delta W_{ef}\propto-x_f\Delta x_e\exp(-\Delta E_e/2)$ for $e\ne f$ and $\Delta\theta_e\propto\Delta x_e\exp(-\Delta E_e/2)$. After learning, average the two entries $W_{ef}$ and $W_{fe}$ to restore symmetry. For the gradient of $K$, the differences are those of a forced flip: $\Delta x_e=1-2x_e$ and $\Delta E_e=E_{x^{(e)}}-E_x$, with $x^{(e)}$ equal to $x$ except at $e$. The threshold update need not flip that bit; the objective nevertheless includes that neighbour.

## Depends on

- [The one-coordinate energy identity with thresholds](../../../../ComputerScience/machine-learning/neural-networks/hopfield/energy-with-threshold-update.md)
- [Convergence under a fair schedule](../../../../ComputerScience/machine-learning/neural-networks/hopfield/exists-stable-tail.md)

## Expansion

In a $p$-corrupted $k$-clique on $2k$ vertices, Bernstein's inequality shows that with high probability every clique edge has about $2k$ present neighbouring edges and every non-clique edge touching the clique has at most about $k(1+2p)$; disjoint edges do not matter when $y=0$. A clique edge is switched on iff its input exceeds $z$ and a non-clique edge is switched off iff its input is at most $z$, so storage of the corrupted clique in one update requires $2kx > z \ge k(1+2p)x$ up to lower-order terms. The choice $x = 2z/(3k-5) \approx 2z/(3k)$ meets this for $p<\tfrac14$, while choosing $x$ halfway between $z/(2k)$ and $z/(k(1+2p))$ meets it for every $p<\tfrac12$. The capacity is exponential in $\sqrt n$ while each neuron has only $O(\sqrt n)$ nonzero inputs, and the basins have radius proportional to $n$ in expected Hamming distance.

## Sources

- C. J. Hillar, N. M. Tran, "Robust Exponential Memory in Hopfield Networks", Journal of Mathematical Neuroscience (2018), Background (Eqs. (2)–(5)), Sect. 3 (Eqs. (6)–(8), Theorems 1–2), Sect. 5 (Proposition 1, Corollary 1, proofs of Theorems 1–2), <https://doi.org/10.1186/s13408-017-0056-2>, PMCID PMC5770423.
