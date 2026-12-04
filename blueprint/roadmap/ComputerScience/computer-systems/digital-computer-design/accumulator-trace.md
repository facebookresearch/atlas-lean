# A three-bit datapath realizes the accumulator trace

Connect a three-bit ripple-carry adder, two word multiplexers and a rising-edge D register. At each edge let $q$ be the old register output, $x$ the unsigned three-bit input, and $r,e$ the reset and enable bits. Write $M(s,u,v)$ for the word $u$ if $s=1$ and the word $v$ otherwise. With carry-in zero and carry-out discarded, wire the adder's low sum $s$ and register input $D$ as

$$
s=(q+x)\bmod 8,\qquad D=M(r,0,M(e,s,q)).
$$

For any common initial word and any finite sequence of sampled inputs, the register outputs, including that initial word, equal the states of the [accumulator instruction recurrence](accumulator-instruction-step.md) at every edge. This is equality of sampled words in an ideal synchronous model, not of continuous-time waveforms.

## Wire the feedback before tracing it

```text
q (old register output) ─┐
                        ├─► [3-bit adder, carry-in 0] ─► low sum ─► 1 ┐
x (operand) ────────────┘                                          ├─► [mux e] ─► 0 ┐
q (hold feedback) ───────────────────────────────────────────────► 0 ┘              ├─► [mux r] ─► D ─► [3-bit ↑ register] ─► q
zero word ───────────────────────────────────────────────────────────────────────► 1 ┘
```

The numbers on the mux inputs are select values, not data values. All data paths carry three bits. Both occurrences of $q$ on the left are the **same** register output on the right. They do not feed a combinational output back into itself. The inner mux chooses sum or old state; the outer mux can replace either choice with zero. The clock drives the register, not the adder or a select input.

## Why all input sequences agree

Assume the two old states agree just before an edge. If reset is high, the outer mux supplies zero regardless of enable. Otherwise it passes the inner mux: with enable high the low sum is the unsigned sum modulo eight, and with enable low the input is the old state. These are exactly the three cases of the instruction step. The register captures that input on the rising edge. The empty input sequence preserves the common initial word; applying the one-edge argument to the next input proves agreement for every prefix. If the initial words are unknown and different, the first sampled reset brings both to zero; the argument then applies from that point on.

## Worked trace

Start observing **after** a reset edge. Each later row consumes one input, not one combinational gate delay. The low sum can change even when the mux does not select it.

| Rising edge | Reset | Enable | Input | Old word | Low sum | Word after edge |
|---|---:|---:|---:|---:|---:|---:|
| Initial reset | 1 | 0 | 0 | arbitrary | irrelevant | 0 |
| Add six | 0 | 1 | 6 | 0 | 6 | 6 |
| Hold | 0 | 0 | 3 | 6 | 1 | 6 |
| Add five | 0 | 1 | 5 | 6 | 3 | 3 |
| Reset while enabled | 1 | 1 | 7 | 3 | 2 | 0 |

The observed words are **0, 6, 6, 3, 0**. On the add-five edge an unbounded integer accumulator would store $11$ rather than $3$; its trace would be $0,6,6,11,0$. Even a faulty three-bit adder that returns zero only for the operand pair $(0,1)$ and otherwise returns the correct low sum passes this trace. Starting from reset, a single enabled add of one distinguishes that circuit. Neither the example nor the induction supplies a clock period or a setup or hold margin.

## Depends on

- [Instruction step of a three-bit accumulator](accumulator-instruction-step.md)
- [A rising-edge register with reset and enable](reset-enable-register.md)
- [Static two-path multiplexer function](../../../TheoryOfComputation/circuit-complexity/boolean-circuits/arrival-times-of-a-circuit-with-gate-delays/static-mux-hazard-under-transport-delay/mux-function.md)
- [Ripple-carry adder](../../../TheoryOfComputation/circuit-complexity/ripple-carry-adder/ripple-carry-adder.md)

## Proof depends on

- [Instruction step of a three-bit accumulator](accumulator-instruction-step.md)
- [A rising-edge register with reset and enable](reset-enable-register.md)
- [Static two-path multiplexer function](../../../TheoryOfComputation/circuit-complexity/boolean-circuits/arrival-times-of-a-circuit-with-gate-delays/static-mux-hazard-under-transport-delay/mux-function.md)
- [Sum bits of the ripple-carry adder](../../../TheoryOfComputation/circuit-complexity/ripple-carry-adder/ripple-carry-adder-sum.md)

## Sources

- MIT, [*Computation Structures*, §7.8.1 “Multiplexors”](https://computationstructures.org/notes/combinational_logic/notes.html#TARGET_7.8.1) and [§8.3.2 “Adding logic to clocked devices”](https://computationstructures.org/notes/sequential_logic/notes.html#TARGET_8.3.2): the selected data path and a state register fed by combinational next-state logic.
- Cornell CS 3410, [“Stateful Logic,” §Register](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/state.html#register) and [“Processors,” §Data Path](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/proc.html#data-path): rising-edge word capture and feeding an adder result back to registers. The wiring, instruction subset and trace above specialize these component rules; they are not Cornell's example program.
