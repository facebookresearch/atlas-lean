# Three-speed transmission with a mode display

Heymann and Degani's transmission has initial state $L_1$ and eight states, which the three speed modes partition as

$$
L=\{L_1,L_2,L_3\},\qquad M=\{M_1,M_2\},\qquad H=\{H_1,H_2,H_3\}.
$$

Its display indicates the current mode alone: low ($L$), medium ($M$) or high ($H$).

There are four events. For each event $a$, write $R_a$ for the set of pairs $(q,r)$ with $q\xrightarrow{a}r$. The lever commands an upshift $\beta$ or a downshift $\rho$:

$$
\begin{aligned}
R_\beta &= \{(L_1,M_1),(L_2,M_1),(L_3,H_1),(M_1,H_1),(M_2,H_2)\},\\
R_\rho &= \{(H_1,M_2),(H_2,M_2),(H_3,M_2),(M_1,L_3),(M_2,L_3)\}.
\end{aligned}
$$

The automatic upshift $\delta$ and downshift $\gamma$ move within a mode:

$$
\begin{aligned}
R_\delta &= \{(L_1,L_2),(L_2,L_3),(M_1,M_2),(H_1,H_2),(H_2,H_3)\},\\
R_\gamma &= \{(L_2,L_1),(L_3,L_2),(M_2,M_1),(H_2,H_1),(H_3,H_2)\}.
\end{aligned}
$$

## Depends on

- [Interactive device state machines](../interactive-device-state-machines.md)
- [Modes of an interactive device](device-modes.md)

## Proof depends on

None.

## Sources

- M. Heymann and A. Degani, [*Constructing Human-Automation Interfaces: A Formal Approach*](https://cdn.aaai.org/HCI/2002/HCI02-019.pdf), HCI-Aero 2002, p. 120, Figure 1 (states, modes, initial state and labelled transitions), and p. 121, Figures 2–3 and Evaluation of Interfaces (the first display).
