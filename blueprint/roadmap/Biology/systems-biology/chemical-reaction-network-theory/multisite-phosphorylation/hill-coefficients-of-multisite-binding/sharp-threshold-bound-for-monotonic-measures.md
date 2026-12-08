# Sharp threshold bound for monotonic measures

Sharp-threshold theory asks how fast the probability of an increasing event changes with the occupation parameter $p$ of a multisite system. This page gives a lower bound on that derivative for monotonic measures with a transitive symmetry, in terms of the number $N$ of sites.

**Setting.** A macromolecule has $N$ sites; a configuration is $n = (n_1,\dots,n_N) \in \{0,1\}^N$. Let $\mu$ be a positive probability measure on $\{0,1\}^N$ and, for $0<p<1$, let $\mu_p(n)=Z_p^{-1}\mu(n)\prod_ip^{n_i}(1-p)^{1-n_i}$ ($Z_p$ normalizing), which is the law $\pi(n) = \mu(n)\,v^{|n|}/Z(v)$ of a multisite binding system at ligand concentration $v=p/(1-p)$. Write $\mu_p(n_i=1)$ for the probability under $\mu_p$ that site $i$ is occupied.

For configurations $n, n'$, write $n \ge n'$ when $n_i \ge n'_i$ for every site $i$. An event $A\subseteq\{0,1\}^N$ is increasing when $n\in A$ whenever $n \ge n'$ for some $n'\in A$. The measure $\mu_p$ is monotonic when, for every set $J$ of sites, the conditional law on $J$ given the configuration outside $J$ gives increasing events in $J$ a probability that is nondecreasing in that configuration. A group of permutations of the sites acts transitively when, for any two sites $i$ and $j$, some permutation in it maps $i$ to $j$; a permutation $\sigma$ acts on configurations by $(\sigma n)_i = n_{\sigma^{-1}(i)}$, and it leaves $\mu$ and $A$ invariant when $\mu(\sigma n) = \mu(n)$ for all $n$ and $\sigma A = A$.

**Theorem.** There is an absolute constant $c>0$, independent of $N$, $\mu$, $A$ and $p$, such that the following holds for every increasing event $A\subseteq\{0,1\}^N$: if $\mu_p$ is monotonic for every $p$ and some subgroup of the permutations of the $N$ sites acts transitively and leaves both $\mu$ and $A$ invariant, then

$$\frac{d}{dp}\mu_p(A) \ge \frac{c\,\alpha_p}{p(1-p)}\min\{\mu_p(A),1-\mu_p(A)\}\ln N,\qquad \alpha_p=\mu_p(n_i=1)\big(1-\mu_p(n_i=1)\big),$$

where $\alpha_p$ does not depend on $i$ by transitivity.

This Friedgut–Kalai-type bound yields switch-like responses as $N$ grows.

## Sources

- Michaël Dougoud, Christian Mazza and Laura Vinckenbosch, "Ultrasensitivity and sharp threshold theorems for multisite systems", arXiv:1511.03150 (2015), Theorem 2, <https://doi.org/10.48550/arXiv.1511.03150>. Published version: Journal of Physics A: Mathematical and Theoretical 50 (2017) 075601, <https://doi.org/10.1088/1751-8121/aa54e3>.
