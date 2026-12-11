# Fixed-confidence identification by successive elimination

Consider $k\ge1$ arms whose
rewards lie almost surely in $[0,1]$, with means $\mu_i$ and a unique best arm $b$. For
$0\lt \delta<1$, use successive elimination with radius $r_t=\sqrt{\log(5kt^2/\delta)/t}$
after each active arm has been drawn $t$ times. Set $\Delta_i=\mu_b-\mu_i$.

For $i\ne b$, let $c_i=\lceil128\log(8k/(\delta\Delta_i))/\Delta_i^2\rceil$.
With probability at least $1-\delta$ over the independent reward stacks, all of the following
hold together. The best arm survives every phase. Each other arm $i$ is eliminated by phase
$c_i$ and is drawn at most $c_i$ times. By the largest such cutoff the only survivor is $b$;
the largest cutoff of an empty family is zero. Counting no draws after a singleton remains,
the number of draws through any phase is at most $2\sum_{i\ne b}c_i$, and for $k\ge2$ at most
$1028\sum_{i\ne b}\log(k/(\delta\Delta_i))/\Delta_i^2$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), §2.1, p. 1082; §3.1, Algorithm 3, p. 1086, and Theorem 8, pp. 1086–1087. The source gives the sample bound up to a multiplicative constant; it does not specify these numerical cutoffs. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
