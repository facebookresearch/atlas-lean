# A rising-edge register with reset and enable

A synchronous reset takes priority over a write. Fix a width $w$ and a common rising-edge clock for all $w$ bits. Let $q$ be the stored word before an edge, $d$ the sampled data word, and $r,e$ the sampled reset and enable bits. The word stored after that edge is

$$
R(q,r,e,d)=\begin{cases}0 & r=1,\\ d & r=0,\ e=1,\\ q & r=0,\ e=0.\end{cases}
$$

Here $0$ is the all-zero word of width $w$. In this discrete-time model the stored word does not change between rising edges. No power-on value is assumed.

## Sources

- [AMD, *7 Series FPGA and Zynq-7000 SoC Libraries Guide*, UG953 (2023.1), FDRE, “Introduction” and “Logic Table”](https://docs.amd.com/r/2023.1-English/ug953-vivado-7series-libraries/FDRE?contentId=dAJLf6ofd61o13t9DiJlRQ): the three rows specify reset, hold and load for one bit. Only the clocked input behavior is used, not the device's configuration or power-on behavior.
- [Cornell CS 3410, “Stateful Logic,” §Register](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/state.html#register): parallel flip-flops sharing a clock store a word. Applying the same control bits to every bit gives the word rule above.
