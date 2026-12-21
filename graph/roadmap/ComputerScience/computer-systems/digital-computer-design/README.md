# Clocked digital datapaths

An adder computes a function of today's inputs. Wiring its low sum back through a register makes a machine whose next answer can depend on every earlier input. The register also breaks the feedback cycle: combinational logic reads the old word while it prepares the next one.

## From gates to words

Start with the [static multiplexer](../../../TheoryOfComputation/circuit-complexity/boolean-circuits/arrival-times-of-a-circuit-with-gate-delays/static-mux-hazard-under-transport-delay/mux-function.md), then follow the [ripple-carry sum](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/ripple-carry-adder/ripple-carry-adder-sum.md) and the [carry-lookahead sum](../../../TheoryOfComputation/circuit-complexity/circuit-constructions-and-gate-bases/kogge-stone-adder/carry-lookahead-adder-sum.md). A word selector chooses all its bits together; an adder's low word omits the final carry. Equal static functions can still have [different timed behavior](../../../TheoryOfComputation/circuit-complexity/boolean-circuits/arrival-times-of-a-circuit-with-gate-delays/static-mux-hazard-under-transport-delay/mux-trace-example.md).

## From words to instructions

First specify what the register samples. Then describe the instruction without choosing gates. Finally, follow the feedback path, calculate a short trace and justify agreement beyond that trace.

- [A rising-edge register with reset and enable](reset-enable-register.md)
- [Instruction step of a three-bit accumulator](accumulator-instruction-step.md)
- [A three-bit datapath realizes the accumulator trace](accumulator-trace.md)
- [Next state of a reset-enable register](next.md)
- [Rising edge of a clock](rising-edge.md)
