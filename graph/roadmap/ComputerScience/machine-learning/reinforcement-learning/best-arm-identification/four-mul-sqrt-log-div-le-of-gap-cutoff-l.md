# Confidence radius at most a quarter of the gap from the cutoff on

For reals $D>0$ and
$0\lt \delta\le 1$ and natural numbers $k$ and $t$ with $t\ge t(D,k,\delta)$, where
$t(D,k,\delta)=\lceil 128\ln(8k/(\delta D))/D^2\rceil$ is the least natural number at least
$128\ln(8k/(\delta D))/D^2$,

$$4\sqrt{\ln(5kt^2/\delta)/t}\le D.$$

With Lean's conventions $x/0=0$ and $\ln 0=0$, the left side is $0$ when $k=0$ or $t=0$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086), for the radius $\alpha_t=\sqrt{\ln(cnt^2/\delta)/t}$ with $n$ arms and a constant $c$, and the proof of Theorem 8 (p. 1087): with $c>4$, an arm of gap $\Delta_i$ is eliminated at a round $t_i$ with $\Delta_i-2\alpha_{t_i}\ge 2\alpha_{t_i}$, that is $4\alpha_{t_i}\le\Delta_i$, and $t_i=O(\ln(n/(\delta\Delta_i))/\Delta_i^2)$. The source gives no explicit round: the case $c=5$, with $k$ arms, the gap $D$ in the role of $\Delta_i$ and the cutoff $t(D,k,\delta)$ with its constants $128$ and $8$, is proved here.
