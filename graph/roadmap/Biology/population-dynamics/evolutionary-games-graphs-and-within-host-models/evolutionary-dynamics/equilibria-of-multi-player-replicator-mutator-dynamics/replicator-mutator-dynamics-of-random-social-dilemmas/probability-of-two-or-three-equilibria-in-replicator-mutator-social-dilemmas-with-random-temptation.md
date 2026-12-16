# Number of equilibria of replicator–mutator social dilemmas with a random temptation payoff

**Model.** Two strategies, cooperate (frequency $x$) and defect (frequency $1 - x$), play a pairwise game with payoffs $R = 1$ (mutual cooperation), $P = 0$ (mutual defection), sucker's payoff $S$ and temptation $T$, and mutate into each other with the symmetric matrix $\begin{pmatrix}1-q & q\\ q & 1-q\end{pmatrix}$, for real $T$, $S$ and $q$. The equilibria are the $x \in [0,1]$ at which both components of the replicator–mutator field $\dot x_i = \sum_j x_j f_j(\mathbf{x})q_{ji} - x_i\bar f(\mathbf{x})$ vanish in the state $(x, 1 - x)$, where $f_i(\mathbf{x})$ is the payoff of strategy $i$ against $\mathbf{x}$ and $\bar f(\mathbf{x}) = \sum_j x_j f_j(\mathbf{x})$. The four dilemmas are the Prisoner's Dilemma (PD: $1 < T \le 2$, $-1 \le S < 0$), Snow-Drift (SD: $1 < T \le 2$, $0 < S < 1$), Stag Hunt (SH: $0 < T < 1$, $-1 \le S < 0$) and Harmony (H: $0 \le T < 1$, $0 < S \le 1$).

**Theorem.** For items 2–5, let $\sigma>0$ and $0<q<\frac12$, and define

$$s_1 = \frac{-q(1-q)}{1-2q}, \quad s_2 = \frac{q}{q-1}, \quad T_3 = \frac{(q-1)S}{q}, \quad T_{1,2} = \frac{-\big((1-q)qS + q^2 + 2q - 1\big) \mp 2\sqrt{2q^3 - q^2 - (2q^3 - 3q^2 + q)S}}{(1-q)^2}.$$

Here the real square root is read as $0$ on negative inputs; the formulas that use $T_1$ or $T_2$ have nonnegative radicands.

Let $T \sim \mathcal{N}(T_0, \sigma^2)$ with $S$ fixed, and let $p_k$ be the probability that the dynamics has exactly $k$ equilibria (a set of infinitely many equilibria counts as $0$).

1. For all real $T$, $S$ and $q$, the equilibria are the roots in $[0,1]$ of

    $$(T + S - 1)x^3 + \big(1 - T - 2S + q(S - 1 - T)\big)x^2 + \big(S + q(T - S)\big)x = 0;$$

    $x = 0$ is always one of them, and the nonzero equilibria are exactly the roots in $(0,1]$ of the quadratic $h(x) = ax^2 + bx + c$ with $a = T + S - 1$, $b = 1 - T - 2S + q(S - 1 - T)$, $c = S + q(T - S)$.

2. For all real $T_0$ and $S$, $p_2 = \frac12 - \frac12\,\mathrm{erf}\!\Big(\frac{T_3 - T_0}{\sigma\sqrt2}\Big)$.
3. In the SD and H games ($T_0$ and $S$ in the game's ordering), $p_3 = 1 - p_2$, $p_1 = 0$ and $p_2 > \frac12 - \frac12\,\mathrm{erf}\big(-\frac{S + T_0}{\sigma\sqrt2}\big) > \frac12$; as a function of $q \in (0, \frac12)$, $p_2$ is strictly decreasing and tends to $1$ as $q \to 0^+$.
4. In the PD and SH games ($T_0$ and $S$ in the game's ordering), $p_1 = 1 - p_2 - p_3$ with

    $$p_3 = \begin{cases}\frac12\Big[1 + \mathrm{erf}\Big(\frac{T_1 - T_0}{\sigma\sqrt2}\Big)\Big], & S \le s_1,\\[4pt] \frac12\Big[1 + \mathrm{erf}\Big(\frac{T_1 - T_0}{\sigma\sqrt2}\Big) + \mathrm{erf}\Big(\frac{T_3 - T_0}{\sigma\sqrt2}\Big) - \mathrm{erf}\Big(\frac{T_2 - T_0}{\sigma\sqrt2}\Big)\Big], & s_1 < S < s_2,\\[4pt] \frac12\Big[1 + \mathrm{erf}\Big(\frac{T_3 - T_0}{\sigma\sqrt2}\Big)\Big], & S \ge s_2;\end{cases}$$

    as a function of $q \in (0, \frac12)$, $p_2$ is strictly increasing and tends to $0$ as $q \to 0^+$.

5. Let instead $S \sim \mathcal{N}(S_0, \sigma^2)$ with $T = T_0$ fixed, $T_0$ and $S_0$ in the ordering of one of the four games, let $p_k$ be the probability of exactly $k$ equilibria, and let

    $$S_{1,2} = \frac{(q-1)(T_0+1) \mp 2\sqrt{T_0 - 2qT_0}}{q}, \qquad S_3 = \frac{-qT_0}{1-q}.$$

    Then $p_1 = 1 - p_2 - p_3$, $p_2 = \frac12 - \frac12\,\mathrm{erf}\!\Big(\frac{S_3 - S_0}{\sigma\sqrt2}\Big)$ and

    $$p_3 = \begin{cases}\frac12\Big[1 + \mathrm{erf}\Big(\frac{S_1 - S_0}{\sigma\sqrt2}\Big)\Big], & T_0 \ge \frac{(1-q)^2}{1-2q},\\[4pt] \frac12\Big[1 + \mathrm{erf}\Big(\frac{S_1 - S_0}{\sigma\sqrt2}\Big) + \mathrm{erf}\Big(\frac{S_3 - S_0}{\sigma\sqrt2}\Big) - \mathrm{erf}\Big(\frac{S_2 - S_0}{\sigma\sqrt2}\Big)\Big], & T_0 \le \frac{(1-q)^2}{1-2q};\end{cases}$$

    At equality, $S_2=S_3$, so the two expressions for $p_3$ agree. As a function of $q \in (0, \frac12)$, $p_2$ is nondecreasing in all four games, and strictly increasing when $T_0 > 0$.

## Proof sketch

For $0<q<1/2$, $x=1$ is not an equilibrium. The change of variable $t=x/(1-x)$ identifies the nonzero equilibria with positive roots of a quadratic. Its discriminant and the signs of its root sum and product determine the count. Integrating over the corresponding regions for the random payoff gives the Gaussian probability formulas.

## Remarks

The source's claims beyond the statement above. Chen et al. (arXiv:2303.16558v1, §2.2 and §3.1, Eq. (5)) use $0\le T\le2$ and $-1\le S\le1$ for the social dilemmas. Section 3.1 discusses $q=0$ and $q=1/2$ before analysing $0<q<1/2$. Theorem 1 (§2.3) restricts $T_0$ and $S$ to a game's ordering and uses a non-strict first inequality in the lower bound in item 3. Theorem 2 (§2.3) gives the two $p_3$ expressions with strict inequalities, leaving the equality case out.

For random $S$, Lemma 2 (§4.1) asserts that $p_2$ increases with $q$ in every game, but its proof uses $T_0>0$. At the Harmony endpoint $T_0=0$ allowed by §2.2(iv), $S_3=0$ independently of $q$, so $p_2$ is constant.

The statement of the source's Theorem 2 writes this $p_2$ as $\frac12 - \frac12\,\mathrm{erf}\big(-\frac{qT_0/(1-q) - S_0}{\sigma\sqrt2}\big)$, with the sign of $S_0$ reversed; the preprint's Section 4.1 derives $\frac12 - \frac12\,\mathrm{erf}\big(\frac{-qT_0/(1-q) - S_0}{\sigma\sqrt2}\big)$ (Eq. (20)), the formula above. The source's formulas write $\eta$ for this $\sigma$.

The source's Theorem 2 asks that $T_0$ and $S$ satisfy the ordering of the game; for a Gaussian $S$ this is read for its mean $S_0$, as in the source's simulations (Section 4.3), which take $S_0$ at the midpoint of the game's interval for $S$.

## Sources

- Luoer Chen, Churou Deng, Manh Hong Duong and The Anh Han, "On the number of equilibria of the replicator-mutator dynamics for noisy social dilemmas", *Chaos, Solitons & Fractals* 180 (2024), 114565, <https://doi.org/10.1016/j.chaos.2024.114565>. Preprint version: arXiv:2303.16558v1 (2023), model and game parameterization (Section 2), Theorems 1 and 2 (Section 2.3), equilibrium analysis and thresholds (Section 3.1), the probabilities for a random temptation (Sections 3.2–3.3) and for a random sucker's payoff (Sections 4.1–4.2, Eq. (20)), Lemmas 1 and 2, <https://doi.org/10.48550/arXiv.2303.16558>.
