# The speed display does not predict a manual upshift from low

In the three-speed transmission, the current display and the manual command do not always determine the next speed mode. With the display showing low, a manual upshift can lead to either medium or high.

More precisely, for a displayed mode $B$ and manual command $a$, let

$$
N(B,a)=\{\mathrm{mode}(r):\text{there is a state }q\text{ with }\mathrm{obs}(q)=B\text{ and }q\xrightarrow{a}r\}.
$$

For the upshift $\beta$ and downshift $\rho$, the possible next modes for the enabled commands are

$$
\begin{aligned}
N(L,\beta)&=\{M,H\}, & N(M,\beta)&=\{H\},\\
N(H,\rho)&=\{M\}, & N(M,\rho)&=\{L\},
\end{aligned}
$$

where $L$, $M$ and $H$ denote low, medium and high respectively.

## Depends on

- [Interactive device state machines](../interactive-device-state-machines.md)
- [Modes of an interactive device](device-modes.md)
- [Three-speed transmission with a mode display](transmission.md)

## Proof depends on

None.

## Sources

- M. Heymann and A. Degani, [*Constructing Human-Automation Interfaces: A Formal Approach*](https://cdn.aaai.org/HCI/2002/HCI02-019.pdf), HCI-Aero 2002, p. 120, Figure 1 and p. 121, Evaluation of Interfaces, the comparison of manual shifts for the display in Figure 2.
