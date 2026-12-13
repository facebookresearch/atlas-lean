# Declaring a winner between two treatments by successive elimination

Let $b$ and $a$ be
arms of a two-arm experiment with rewards in $[0,1]$ and means $\mu_b>\mu_a$. Write
$D=\mu_b-\mu_a$ and take $0\lt \delta<1$. With probability at least $1-\delta$, the better arm
remains at every phase. By $c=\lceil128\log(16/(\delta D))/D^2\rceil$ samples per
arm the only survivor is $b$, and no more than $2c$ draws are taken before stopping. The
confidence is over independent reward stacks; it is not a statement about a fixed sample split.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), §3.1, Algorithm 3, p. 1086, and Theorem 8, pp. 1086–1087, specialized to two arms. The source does not give this numerical cutoff. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
