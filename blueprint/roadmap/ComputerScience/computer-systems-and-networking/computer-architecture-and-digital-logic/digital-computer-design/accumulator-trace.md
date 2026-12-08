# A three-bit datapath realizes the accumulator trace

Connect a three-bit ripple-carry adder, two word multiplexers and a rising-edge D register. At each edge let $q$ be the old register output, $x$ the unsigned three-bit input, and $r,e$ the reset and enable bits. Write $M(s,u,v)$ for the word $u$ if $s=1$ and the word $v$ otherwise. With carry-in zero and carry-out discarded, wire the adder's low sum $s$ and register input $D$ as

$$
s=(q+x)\bmod 8,\qquad D=M(r,0,M(e,s,q)).
$$

Start the circuit and the recurrence at any common word and give both machines any finite sequence of inputs. At each rising edge, take that edge as time $0$ and write $d(t)$ for the word on the register's data pins. Assume $d(0)=D$ as computed above. Also assume the [capture check at the receiving register](../../../../TheoryOfComputation/circuit-and-algebraic-complexity/boolean-circuits-and-parallel-classes/boolean-circuits/contamination-delays-and-hold-time-certificates/capture-met.md) with zero clock uncertainty: for nonnegative setup and hold times, $d(t)=d(0)$ whenever $-t_{setup}\le t<t_{hold}$. Then the register outputs, including the initial word, equal the states of the [accumulator instruction recurrence](accumulator-instruction-step.md) at every edge. This is equality of sampled words, not of continuous-time waveforms.

## Wire the feedback before tracing it

```text
q (old register output) ─┐
                         ├─► [3-bit adder, carry-in 0] ─► low sum ─► 1 ┐
x (operand) ─────────────┘                                             ├─► [mux e] ─► 0 ┐
q (hold feedback) ─────────────────────────────────────────────────► 0 ┘                ├─► [mux r] ─► D ─► [3-bit ↑ register] ─► q
zero word ──────────────────────────────────────────────────────────────────────────► 1 ┘
```

The numbers on the mux inputs are select values, not data values. All data paths carry three bits; each word mux is three one-bit selectors sharing a select wire. Both occurrences of $q$ on the left are the **same** register output on the right. They do not feed a combinational output back into itself. The inner mux chooses sum or old state; the outer mux can replace either choice with zero. The clock drives the register, not the adder or a select input.

## Why all input sequences agree

Assume the two old states agree just before an edge. If reset is high, the outer mux supplies zero regardless of enable. Otherwise it passes the inner mux: with enable high its output is the low sum, and with enable low it is the old state. Thus the two muxes and plain register realize the [reset-and-enable register rule](reset-enable-register.md) with data $s$: the captured word is $R(q,r,e,s)=F(q,r,e,x)$. The empty input sequence preserves the common initial word; applying this one-edge argument to the next input proves agreement for every prefix. Even from different initial words, a sampled reset, if one occurs, brings both to zero; the argument then applies from that point on.

## Worked trace

Start observing **after** a reset edge. Each later row consumes one input, not one combinational gate delay. The low sum can change even when the mux does not select it.

| Rising edge | Reset | Enable | Input | Old word | Low sum | Word after edge |
|---|---:|---:|---:|---:|---:|---:|
| Initial reset | 1 | 0 | 0 | arbitrary | irrelevant | 0 |
| Add six | 0 | 1 | 6 | 0 | 6 | 6 |
| Hold | 0 | 0 | 3 | 6 | 1 | 6 |
| Add five | 0 | 1 | 5 | 6 | 3 | 3 |
| Reset while enabled | 1 | 1 | 7 | 3 | 2 | 0 |

The observed words are **0, 6, 6, 3, 0**. On the add-five edge an unbounded integer accumulator would store $11$ rather than $3$; its trace would be $0,6,6,11,0$. A faulty three-bit adder that differs from the correct adder only on the ordered pair (old word, operand) $=(0,1)$, where it outputs zero, also passes this trace. Starting from reset, a single enabled add of one distinguishes that circuit. Neither the example nor the induction supplies a clock period or a setup or hold margin.

## Depends on

- [Instruction step of a three-bit accumulator](accumulator-instruction-step.md)
- [A rising-edge register with reset and enable](reset-enable-register.md)
- [Capture check at the receiving register](../../../../TheoryOfComputation/circuit-and-algebraic-complexity/boolean-circuits-and-parallel-classes/boolean-circuits/contamination-delays-and-hold-time-certificates/capture-met.md)
- [Static two-path multiplexer function](../../../../TheoryOfComputation/circuit-and-algebraic-complexity/boolean-circuits-and-parallel-classes/boolean-circuits/arrival-times-of-a-circuit-with-gate-delays/static-mux-hazard-under-transport-delay/mux-function.md)
- [Ripple-carry adder](../../../../TheoryOfComputation/circuit-and-algebraic-complexity/boolean-circuits-and-parallel-classes/ripple-carry-adder/ripple-carry-adder.md)

## Proof depends on

- [Instruction step of a three-bit accumulator](accumulator-instruction-step.md)
- [A rising-edge register with reset and enable](reset-enable-register.md)
- [Capture check at the receiving register](../../../../TheoryOfComputation/circuit-and-algebraic-complexity/boolean-circuits-and-parallel-classes/boolean-circuits/contamination-delays-and-hold-time-certificates/capture-met.md)
- [Static two-path multiplexer function](../../../../TheoryOfComputation/circuit-and-algebraic-complexity/boolean-circuits-and-parallel-classes/boolean-circuits/arrival-times-of-a-circuit-with-gate-delays/static-mux-hazard-under-transport-delay/mux-function.md)
- [Sum bits of the ripple-carry adder](../../../../TheoryOfComputation/circuit-and-algebraic-complexity/boolean-circuits-and-parallel-classes/ripple-carry-adder/ripple-carry-adder-sum.md)

## Sources

- MIT, [*Computation Structures*, §7.8.1 “Multiplexors”](https://computationstructures.org/notes/combinational_logic/notes.html#TARGET_7.8.1) and [§8.3.2 “Adding logic to clocked devices”](https://computationstructures.org/notes/sequential_logic/notes.html#TARGET_8.3.2): the selected data path and a state register fed by combinational next-state logic.
- Cornell CS 3410, [“Stateful Logic,” §Register](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/state.html#register) and [“Processors,” §Data Path](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/proc.html#data-path): rising-edge word capture and feeding an adder result back to registers. The wiring, instruction subset and trace above specialize these component rules; they are not Cornell's example program.
