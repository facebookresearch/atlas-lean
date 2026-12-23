# A rising-edge register with reset and enable

A synchronous reset takes priority over a write. Fix a width $w$ and a common rising-edge clock for all $w$ bits. Let $q$ be the stored word before an edge, $d$ the sampled data word, and $r,e$ the sampled reset and enable bits. The word stored after that edge is

$$
R(q,r,e,d)=\begin{cases}0 & r=1,\\ d & r=0,\ e=1,\\ q & r=0,\ e=0.\end{cases}
$$

Here $0$ is the all-zero word of width $w$. Time is discrete: the step from $n$ to $n + 1$ is a rising edge when the clock is low at $n$ and high at $n + 1$, and reset, enable and data are sampled at $n + 1$. Between rising edges the stored word does not change. No power-on value is assumed: the run starts at step $0$ from an arbitrary word $q_0$.

## Sources

- [AMD, *7 Series FPGA and Zynq-7000 SoC Libraries Guide*, UG953 (2023.1), FDRE, “Introduction” and “Logic Table”](https://docs.amd.com/r/2023.1-English/ug953-vivado-7series-libraries/FDRE?contentId=dAJLf6ofd61o13t9DiJlRQ): the three rows specify reset, hold and load for one bit. Only the clocked input behavior is used, not the device's configuration or power-on behavior.
- [Cornell CS 3410, “Stateful Logic,” §Register](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/state.html#register): parallel flip-flops sharing a clock store a word. Applying the same control bits to every bit gives the word rule above.
