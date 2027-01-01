# Value of the differential game of cumulated payoffs

Let $A$ and $B$ be finite nonempty sets, $g : A \times B \to \mathbb{R}^k$ a vector payoff and $C \subseteq \mathbb{R}^k$ a closed set. The payoff extends to mixed actions $x \in \Delta(A)$ and $y \in \Delta(B)$ by

$$
g(x, y) = \sum_{a \in A} \sum_{b \in B} x(a)\, y(b)\, g(a, b).
$$

In the zero-sum differential game associated with $C$, player 1 chooses a measurable control $x : [0, 1] \to \Delta(A)$ and player 2 a measurable control $y : [0, 1] \to \Delta(B)$. The state $G(t) \in \mathbb{R}^k$, the cumulated payoff, starts at $G(0) = 0$ and follows

$$
\dot G(t) = g\bigl(x(t), y(t)\bigr), \qquad t \in [0, 1].
$$

Player 1 tries to make the terminal payoff $d(G(1), C)$, the distance from $G(1)$ to $C$, as small as possible, and player 2 tries to make it as large as possible. This node covers the existence of the value of this game in nonanticipative strategies. A nonanticipative strategy of player 1 maps each control $y$ of player 2 to a control $\alpha(y)$ of player 1 such that, for every $t$, controls $y_1$ and $y_2$ that agree almost everywhere on $[0, t]$ have images $\alpha(y_1)$ and $\alpha(y_2)$ that agree almost everywhere on $[0, t]$; nonanticipative strategies $\beta$ of player 2 are defined symmetrically. The upper value is the infimum over nonanticipative strategies $\alpha$ of player 1 of the supremum over controls $y$ of the terminal payoff of the pair $(\alpha(y), y)$, the lower value is the supremum over nonanticipative strategies $\beta$ of player 2 of the infimum over controls $x$ of the terminal payoff of the pair $(x, \beta(x))$, and a value exists when these two numbers coincide.

## Expansion

The general theory recalled by Perchet and Quincampoix applies to dynamics $\dot G = f(t, G, x, y)$ given by a bounded Lipschitz map $f$ and to a Lipschitz terminal payoff. Both the upper value and the lower value are then Lipschitz, and each is a viscosity solution of a Hamilton–Jacobi–Isaacs equation, with Hamiltonians $H^+(t, G, p) = \inf_x \sup_y p \cdot f(t, G, x, y)$ and $H^-(t, G, p) = \sup_y \inf_x p \cdot f(t, G, x, y)$; each of these equations admits exactly one viscosity solution that is bounded and uniformly continuous. When Isaacs' condition $H^+ = H^-$ holds, the two equations are the same, so the upper and lower values agree. Here $f(t, G, x, y) = g(x, y)$ is bilinear in the mixed actions, and Isaacs' condition comes from the minimax theorem, following the proof of Proposition 9 of Perchet and Quincampoix, which uses Sion's minimax theorem.

Perchet and Quincampoix follow instead the average payoff $\gamma$ from a time $s_0 > 0$, with $\dot \gamma(s) = (g(x(s), y(s)) - \gamma(s))/s$, whose solution is $s\, \gamma(s) = s_0\, \gamma(s_0) + \int_{s_0}^{s} g(x(t), y(t))\, dt$. They show that this game admits a value $V(s_0, \gamma_0)$, which is the same for nonanticipative strategies with delay and for piecewise-constant ones, that $V$ is Lipschitz, and that the limit $V(0)$ of $V(s_0, \gamma_0)$ as $s_0 \to 0$ does not depend on $\gamma_0$.

Pages needed: measurable controls and the trajectory of a pair of controls; nonanticipative strategies, with and without delay, and the unique pair of controls a pair of strategies with delay produces; the upper and lower values; the Hamilton–Jacobi–Isaacs equations and the uniqueness of their viscosity solutions; Isaacs' condition from the minimax theorem; and the existence of the value.

## Depends on

None.

## Proof depends on

- [Von Neumann's minimax theorem](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-minimax.md)

## Sources

- V. Perchet, *Approachability, regret and calibration: implications and equivalences*, Journal of Dynamics and Games 1(2) (2014), 181–254; numbering and pages of arXiv:1301.2663v1: proof sketch of Theorem 1.9, p. 28, for the differential game with state the cumulated payoff, $\dot G(t) = g(x(t), y(t))$, $G(0) = 0$ and terminal payoff $d_E(G(1))$, and for the existence of its value by results from differential games. <https://arxiv.org/abs/1301.2663v1>
- V. Perchet and M. Quincampoix, *A differential game on Wasserstein space. Application to weak approachability with partial monitoring*, Journal of Dynamics and Games 6(1) (2019), 65–85; numbering and pages of arXiv:1811.04575v1: §1.2, p. 3, for controls, nonanticipative strategies and the upper and lower values; Appendix (§4), pp. 19–20, (9)–(12), for the Hamilton–Jacobi–Isaacs equations, the uniqueness of their solutions and the value under Isaacs' condition, credited there to Evans and Souganidis among others; §2.1, pp. 6–8, (2)–(4), Definition 4 and Lemma 5, Lemma 8, p. 9, and Proposition 9 with its proof, p. 9, for the average-payoff game; Theorem 20, p. 21. <https://arxiv.org/abs/1811.04575v1>
- L. C. Evans and P. E. Souganidis, *Differential games and representation formulas for solutions of Hamilton–Jacobi–Isaacs equations*, Indiana University Mathematics Journal 33 (1984), 773–797, as credited by Perchet and Quincampoix, p. 3 and p. 20 (not read; unverified).
- Original argument: N. Vieille, *Weak approachability*, Mathematics of Operations Research 17(4) (1992), 781–791, as credited by Perchet, p. 28 (not read; unverified). <https://doi.org/10.1287/moor.17.4.781>
