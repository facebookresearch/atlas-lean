# Confidence radius of successive elimination

For natural numbers $k$ and $t$ and a real
number $\delta$, the confidence radius is

$$\alpha_t = \sqrt{\frac{\log (5 k t^2 / \delta)}{t}},$$

where $\log$ is the real logarithm, extended by $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$,
the square root of a negative number is $0$, and a division by $0$ gives $0$; in particular
$\alpha_0 = 0$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105, §3.1, Algorithm 3, p. 1086, and the proof of Theorem 8, p. 1087. The source uses a constant $c>4$ in the radius; here $c=5$. At zero samples the radius is defined to be zero. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
