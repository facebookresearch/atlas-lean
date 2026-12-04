# Instruction step of a three-bit accumulator

The architectural state is one unsigned word $a\in\{0,\ldots,7\}$. At each rising edge the environment supplies a reset bit $r$, an enable bit $e$ and an unsigned operand $x\in\{0,\ldots,7\}$. The single-edge instruction step is the following total function:

$$
F(a,r,e,x)=\begin{cases}0 & r=1,\\ (a+x)\bmod 8 & r=0,\ e=1,\\ a & r=0,\ e=0.\end{cases}
$$

For inputs $(r_k,e_k,x_k)$ sampled at consecutive edges, $a_{k+1}=F(a_k,r_k,e_k,x_k)$. The output observed after each edge is the new state itself.

## Reading the controls as instructions

When reset is low, decode $e=1$ as **ADD** with operand $x$, and $e=0$ as **HOLD** with the operand ignored. Reset is an external, synchronous override of either instruction. Thus there is no ambiguous fourth instruction when reset and enable are both high. This is an externally issued instruction stream: no fetch engine, program counter, carry flag or memory is part of the architectural state.

For example, adding binary $101$ to $110$ produces the four-bit sum $1011$. The accumulator keeps the low bits $011$; a carry is not a fourth state bit. Holding with operand $101$ instead would leave $110$ unchanged.

## Depends on

- [A rising-edge register with reset and enable](reset-enable-register.md)

## Proof depends on

None.

## Sources

- [Cornell CS 3410, “Processors,” §Data Path](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/proc.html#data-path) and [§Instruction](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/proc.html#instruction) explain how selects, enables and immediate data specify a register update. Cornell's two-register machine is not this one-register example.
- [Cornell CS 3410, “From Switches to Numbers,” §Binary Numbers](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/numbers.html#binary-numbers) and [§Addition](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/numbers.html#addition): binary positional weights and carry. Keeping just weights $1,2,4$ gives reduction modulo eight. The reset convention is the [FDRE logic table (UG953, 2023.1)](https://docs.amd.com/r/2023.1-English/ug953-vivado-7series-libraries/FDRE?contentId=dAJLf6ofd61o13t9DiJlRQ).
