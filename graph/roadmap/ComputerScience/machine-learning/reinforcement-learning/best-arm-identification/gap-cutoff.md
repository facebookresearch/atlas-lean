# Gap-dependent sample cutoff for successive elimination

For a real gap $D$, a natural
number $k$ of arms and a real confidence parameter $\delta$, the cutoff $t(D,k,\delta)$ is the
least natural number that is at least $128\ln(8k/(\delta D))/D^2$, so it is $0$ when that number is
at most $0$; Lean's conventions $x/0=0$ and $\ln 0=0$ apply.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086) and the proof of Theorem 8 (p. 1087). The source states the elimination round of an arm of gap $\Delta_i$ among $n$ arms as $t_i = O(\ln(n/(\delta\Delta_i))/\Delta_i^2)$, for the radius $\alpha_t = \sqrt{\ln(cnt^2/\delta)/t}$ with a constant $c > 4$, and gives no explicit round. The cutoff $t(D,k,\delta)$, with its constants $128$ and $8$, is introduced here, for the gap $D$ in the role of $\Delta_i$ and $k$ arms in the role of $n$.
