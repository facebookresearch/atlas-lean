# Upper bound on the successive-elimination cutoff

For reals $0\lt D\le 1$ and
$0\lt \delta\le 1$ and a natural number $k\ge 1$, the least natural number
$t(D,k,\delta)=\lceil 128\ln(8k/(\delta D))/D^2\rceil$ that is at least
$128\ln(8k/(\delta D))/D^2$ satisfies

$$t(D,k,\delta)\lt \frac{128\ln(8k/(\delta D))}{D^2}+1.$$

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086) and the proof of Theorem 8 (p. 1087), which states the elimination round of an arm of gap $\Delta_i$ among $n$ arms as $O(\ln(n/(\delta\Delta_i))/\Delta_i^2)$ for a constant $c > 4$ in the radius. The source does not state this cutoff, whose constants $128$ and $8$ are chosen here; the bound is proved here, with $D \le 1$ as for gaps between means of rewards in $[0,1]$ (Section 2.1, p. 1082).
