# Probability of three equilibria in random social dilemmas with mutation

**Model.** In an infinite population playing a two-player game with strategies cooperate (C, frequency $x$) and defect (D), payoffs $a_{11} = 1$ (C vs C), $a_{12} = S$ (C vs D), $a_{21} = T$ (D vs C), $a_{22} = 0$, and the symmetric mutation matrix with $q_{11} = q_{22} = 1 - q$ and $q_{12} = q_{21} = q$, for all real $T$, $S$ and $q$ the replicator–mutator dynamics of the cooperators' frequency reduce to

$$\dot x = (T+S-1)x^3 + \big(1 - T - 2S + q(S - 1 - T)\big)x^2 + \big(S + q(T-S)\big)x ,$$

and the equilibria are the roots of the right-hand side in $[0,1]$; for $0 \le q \le 1/2$, $q$ is the probability of mutating to the other strategy. $x = 0$ is always an equilibrium, and for every $q \ge 0$ there are $1$, $2$ or $3$ equilibria, except when $q = 0$, $T = 1$ and $S = 0$, where the right-hand side vanishes and every $x \in [0,1]$ is an equilibrium. Random social dilemmas draw $T$ and $S$ independently and uniformly:

- Prisoner's Dilemma (PD): $T \sim U(1,2)$, $S \sim U(-1,0)$;
- Stag Hunt (SH): $T \sim U(0,1)$, $S \sim U(-1,0)$;
- Snowdrift (SD): $T \sim U(1,2)$, $S \sim U(0,1)$; Harmony (H): $T \sim U(0,1)$, $S \sim U(0,1)$.

Write $p_k^{G}$ for the probability that game $G$ has exactly $k$ equilibria.

**Without mutation.** For $q = 0$ the right-hand side is $x\big[(T+S-1)x^2 + (1-T-2S)x + S\big] = x(x-1)\big((T+S-1)x - S\big)$, and for $T + S \ne 1$ its roots are exactly $0$, $1$ and $S/(T+S-1)$. So every Snowdrift game ($2 \ge T > 1 > S > 0$) and every Stag Hunt game ($1 > T > 0 > S \ge -1$) has three equilibria, and every Prisoner's Dilemma ($2 \ge T > 1 > 0 > S \ge -1$) and every Harmony game ($1 > T \ge 0$, $1 \ge S > 0$) has two; for example, $T = 3/2$ and $S = 1/2$ give $\dot x = x(x - 1/2)(x - 1)$.

**Two equilibria.** For $0 < q \le 1/2$: $p_2^{SD} = p_2^{H} = 1$ and $p_1^{SD} = p_3^{SD} = p_1^{H} = p_3^{H} = 0$; $p_2^{SH} = \frac{q}{2(1-q)}$; $p_2^{PD} = \frac{3q}{2(1-q)}$ for $0 < q \le 1/3$ and $p_2^{PD} = 3 - \frac{1}{2q(1-q)}$ for $1/3 \le q \le 1/2$.

**Theorem (three equilibria).** For $0 < q < 1/2$, let

$$D = \Big\{(x,y) : -1 < x < 0,\ -\tfrac{x^2}{4q} - q < y < -q\Big\}.$$

1. $p_3^{SH} = \frac{1}{1-2q}\,\mathrm{Area}(D \cap D_1)$, where $D_1$ is the quadrilateral with vertices $(-1,-1)$, $(-(1-q), -q)$, $(0,0)$, $(-q, -(1-q))$; explicitly, for $4/9 < q < 1/2$,

    $$p_3^{SH} = 1 - \frac{q}{2(1-q)} - \frac{8\sqrt{q}\,(1-2q)^2}{3(1-q)^3},$$

    and for $0 < q \le 4/9$,

    $$p_3^{SH} = 1 - \frac{q}{2(1-q)} - \frac{1}{1-2q}\left[\frac{(3\sqrt q+2)^2\sqrt q\,\big(5q^{3/2}+3q^2-9q-3\sqrt q+4\big)}{12(\sqrt q+1)^3} + \frac{-27q^3-18q^2-32\sqrt{1-2q}\,q+48q+16\sqrt{1-2q}-16}{12q}\right].$$

2. $p_3^{PD} = \frac{1}{1-2q}\,\mathrm{Area}(D \cap D_2)$, where $D_2$ is the triangle with vertices $(-q, -(1-q))$, $(0, -\frac{1-2q}{1-q})$, $(0,0)$; explicitly, for $4/9 < q < 1/2$,

    $$p_3^{PD} = \frac{(1-2q)^2}{2q(1-q)},$$

    for $\frac{3-\sqrt5}{2} < q \le 4/9$,

    $$p_3^{PD} = \frac{-16\big(\sqrt{1-2q}-1\big)q^{3/2} + 2q^{5/2} + 15q^3 + \big(8\sqrt{1-2q}-25\big)q^2 + q - 8\sqrt{1-2q} + 2\sqrt q\,\big(8\sqrt{1-2q}-5\big) + 5}{6(\sqrt q-1)^3\big(q^{3/2}+q\big)},$$

    and for $0 < q \le \frac{3-\sqrt5}{2}$,

    $$p_3^{PD} = \frac{1}{1-2q}\left[-\frac{2\big(q^3+3q^2+(4\sqrt{1-2q}-6)q-2\sqrt{1-2q}+2\big)}{3q} - \frac{q^3}{2(1-q)}\right];$$

    in all cases $p_3^{PD} \le \frac{q}{2(1-q)}$.

3. For every $q > 0$, each of the four games has $p_1 = 1 - p_2 - p_3$.

## Proof sketch

Dividing out the root $x = 0$ leaves a quadratic whose coefficients are affine in $(T,S)$. In the variables $X = (1-q)(T-1) + qS$ and $Y = q(T-1) + (1-q)S$ (a linear change of variables with Jacobian $1-2q$) the condition "two distinct roots in $(0,1)$" becomes $(X,Y) \in D$, a region bounded by a parabola. The Stag Hunt square maps onto the quadrilateral $D_1$, and the Prisoner's Dilemma square onto a parallelogram whose part with $X \le 0$ is the triangle $D_2$; only that part meets $D$. Computing the area of the intersection gives the piecewise formulas; the breakpoints in $q$ are where the parabola crosses polygon vertices. Two equilibria occur, up to a null set of payoffs, exactly when $S + q(T - S) > 0$, which gives $p_2$.

## Remarks

The source studies payoffs with $0 \le T \le 2$ and $-1 \le S \le 1$ and a mutation probability $q$; its derivation of the cubic holds for all real $T$, $S$ and $q$. The exception to the count of equilibria is derived here from the cubic: its three coefficients vanish together only when $q = 0$, $T = 1$ and $S = 0$, so otherwise the right-hand side has at most three roots, one of them $x = 0$.

Without mutation, the source names the roots $0$, $1$ and $S/(S+T-1)$ without the condition $T + S \ne 1$; for $T + S = 1$ and $S \ne 0$ the right-hand side is $-Sx(x-1)$, with the roots $0$ and $1$ only. Every Snowdrift and Stag Hunt game has $T + S \ne 1$.

The source's Theorem 4 writes the last formula for $p_3^{PD}$ for $0 \le q \le \frac{3-\sqrt5}{2}$; the formula divides by $q$, and the theorem is for $0 < q < 1/2$, so the range starts at $0 < q$.

In the proof of the source's Theorem 4, the point where the line through $(-1,-1)$ and $(-q,-(1-q))$ meets $y = -q$ is written $P = \big(\frac{q^3-3q+1}{q}, -q\big)$; it is $\big(\frac{q^2-3q+1}{q}, -q\big)$. The closed forms are unaffected.

These probabilities give the law of the number of equilibria as a function of the mutation probability; the source derives its mean and variance from them.

## Sources

- Manh Hong Duong and The Anh Han, "Statistics of the number of equilibria in random social dilemma evolutionary games with mutation", *The European Physical Journal B* 94 (2021), 171, <https://doi.org/10.1140/epjb/s10051-021-00181-0>: the model and the random games (Section 1.2), the cubic and its roots without mutation (Section 2.2, Eq. (5)), Theorem 1 (the probabilities of two equilibria, from the 2020 paper below), Theorems 2, 3 and 4, Propositions 1 and 2, Lemma 2 and Box 1. Preprint version: arXiv:2107.06025 (2021), where these are Theorems 1.1, 1.2, 2.3 and 2.6, Propositions 2.2 and 2.4 and Lemma 2.5, <https://doi.org/10.48550/arXiv.2107.06025>.
- Manh Hong Duong and The Anh Han, "On equilibrium properties of the replicator–mutator equation in deterministic and random games", *Dynamic Games and Applications* 10 (2020), 641–663, <https://doi.org/10.1007/s13235-019-00338-8>. Preprint version: arXiv:1904.09805 (2019), Section 3.1 (the probabilities of two equilibria in the four games), <https://doi.org/10.48550/arXiv.1904.09805>.
