# Clausius inequality for arbitrary thermodynamic cycles and existence of entropy

For any thermodynamic cycle exchanging heats $Q_1, \dots, Q_n$ with reservoirs at positive temperatures $T_1, \dots, T_n$, the Kelvin–Planck second law forces $\sum_{i=1}^n Q_i/T_i \le 0$, with equality for every reversible cycle, establishing equilibrium entropy as a state function.

**Theorem (Clausius).** Let a system undergo a closed thermodynamic cycle exchanging heats $Q_1, \dots, Q_n \in \mathbb{R}$ ($Q_i > 0$ absorbed by the system) with $n \ge 1$ thermal reservoirs at absolute temperatures $T_1, \dots, T_n > 0$, delivering total net work $W = \sum_{i=1}^n Q_i$. Assume the Kelvin–Planck statement of the second law and the existence of reversible Carnot cycles operating between any auxiliary reservoir at $T_0 > 0$ and each $T_i$ with heat ratio $Q_{0,i}/T_0 = Q_i/T_i$.

**1. Discrete Clausius inequality.** Every such cycle satisfies

$$
\sum_{i=1}^n \frac{Q_i}{T_i} \le 0.
$$

If the cycle is reversible (so its reversed execution exchanging $-Q_i$ at $T_i$ is also physically admissible), then equality holds: $\sum_{i=1}^n Q_i/T_i = 0$.

**2. Continuous cycle form and state function $S$.** Taking Riemann limits over piecewise-smooth cycles with boundary reservoir temperature $T_{\mathrm{res}} > 0$ yields

$$
\oint \frac{\delta Q}{T_{\mathrm{res}}} \le 0, \qquad \oint_{\mathrm{rev}} \frac{\delta Q_{\mathrm{rev}}}{T} = 0.
$$

Consequently, on a connected equilibrium state space where every pair of states $(A, B)$ is joined by a reversible path, the reversible integral $\int_{A,\mathrm{rev}}^B \delta Q_{\mathrm{rev}}/T$ is path-independent, defining the equilibrium **entropy** $S$ uniquely up to an additive constant, and every adiabatic process from $A$ to $B$ obeys $S(B) \ge S(A)$.

## Context

Generalizes the two-reservoir Carnot bound to arbitrary multi-reservoir and continuous cycles, supplying the macroscopic derivation of the Clausius inequality and the existence of entropy.

## Depends on

- [Equivalence of the Kelvin–Planck and Clausius statements of the second law](kelvin-planck-and-clausius-statements-equivalence.md)
- [Engine efficiency is at most the Carnot efficiency](../../../Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/engine-efficiency-le-carnot-efficiency.md)

## Proof depends on

- [Equivalence of the Kelvin–Planck and Clausius statements of the second law](kelvin-planck-and-clausius-statements-equivalence.md)

## Expansion

Introduce an auxiliary reservoir at $T_0 > 0$ and couple each reservoir $T_i$ to $T_0$ by a reversible Carnot device $C_i$ that restores $Q_i$ to reservoir $T_i$ (so reservoir $T_i$ has zero net heat change) while withdrawing $Q_{0,i} = T_0(Q_i/T_i)$ from $T_0$. The combined cycle (system plus $C_1, \dots, C_n$) interacts only with the single reservoir $T_0$, absorbing total heat $Q_0 = T_0\sum_{i=1}^n Q_i/T_i$ and converting it wholly into net work $W_{\mathrm{tot}} = Q_0$. By Kelvin–Planck, $Q_0 \le 0$; dividing by $T_0 > 0$ gives $\sum_i Q_i/T_i \le 0$. For a reversible cycle, applying the inequality to the reversed cycle gives $-\sum_i Q_i/T_i \le 0$, forcing equality.

## Sources

- R. Clausius, "Über verschiedene für die Anwendung bequeme Formen der Hauptgleichungen der mechanischen Wärmetheorie", *Annalen der Physik* 201, 353–400 (1865), [doi.org](https://doi.org/10.1002/andp.18652010702).
- E. Fermi, *Thermodynamics* (Prentice-Hall, 1937; Dover, 1956), Chapter 4, pp. 46–54.
- C. J. Adkins, *Equilibrium Thermodynamics*, 3rd ed. (Cambridge University Press, 1983), Chapter 5, [doi.org](https://doi.org/10.1017/CBO9781139167703).
