# The sign-preservation game

The **sign-preservation game with reuse** (SPR) with parameters $n, s \in \mathbb{N}$ is played between Player-P (the pointer) and Player-L (the labeler) on $n$ cells numbered $1, \dots, n$, initially empty. The game lasts at most $s$ rounds. In each round:

1. Player-P may terminate the game; otherwise it points at an empty cell $j \in [n]$.
2. Knowing $j$, Player-L may remove any of the minus signs in cells to the left of $j$ and any of the plus signs in cells to the right of $j$.
3. Player-L places a sign, $+$ or $-$, into cell $j$.

Player-P maximizes, and Player-L minimizes, the number of signs remaining at the end. Let $\mathrm{opt}(n, s)$ be the pointer's maximin expected number of remaining signs over mixed strategies, that is, probability distributions over complete legal strategies. Then both players have optimal mixed strategies attaining $\mathrm{opt}(n, s)$: no pointer strategy does better against the labeler's, and no labeler strategy does better against the pointer's. The **sign-preservation game** of Qiao and Valiant is the special case in which Player-P points at each cell at most once and Player-L removes every sign it is allowed to remove. In the sign-preservation game a $+$ sign is preserved exactly when every later sign is placed in a cell with a larger number, and a $-$ sign exactly when every later sign is placed in a cell with a smaller number.

## Remarks

The source's claims beyond the statement above.

Dagan et al., Theorem 1.2 (Equivalence): "If there exists $\varepsilon>0$ such that for all $n\in\mathbb{N}$, $\mathrm{opt}(n,n)\leq O(n^{1-\varepsilon})$, then there exists a forecaster that guarantees calibration error of $O(T^{\frac{2}{3}-\frac{\varepsilon}{18}})$. If instead $\mathrm{opt}(n,n^{\alpha})\geq\Omega(n^{\beta})$ for some constants $\alpha,\beta>0$ and all $n\in\mathbb{N}$, then there exists an adversary that ensures calibration error of at least $\tilde{\Omega}(T^{\frac{\beta+1}{\alpha+2}})$."

## Sources

- M. Qiao, G. Valiant, "Stronger Calibration Lower Bounds via Sidestepping", STOC (2021), arXiv:2012.03454, Section 2 (the game, preservation criterion) and Theorem 4.
- Y. Dagan, C. Daskalakis, M. Fishelson, N. Golowich, R. Kleinberg, P. Okoroafor, "Breaking the T^{2/3} Barrier for Sequential Calibration", STOC (2025), arXiv:2406.13668, Section 2.2 (the game with reuse and its restriction) and Theorem 1.2.
