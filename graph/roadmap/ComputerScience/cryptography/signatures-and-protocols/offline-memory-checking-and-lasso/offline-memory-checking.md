# Offline memory checking with timestamps

Consider a memory whose cells are indexed by a finite set of addresses, initialized to values $v_a^{0}$, and an execution of $T \ge 0$ steps in which step $s\in\{1,\dots,T\}$ reads address $a_s$ and then writes a value $v'_s$ back to the same address. In *offline memory checking* each stored entry is a triple (address, value, timestamp), and the write timestamp is the step number $s$ itself, a trusted, strictly increasing global counter rather than a value chosen by the prover. Each read reports a triple $(a_s, v_s, t_s)$, and the final snapshot reports a triple $(a, v_a^{\mathrm{fin}}, t_a^{\mathrm{fin}})$ for every address $a$, whether or not it was accessed. Define the multisets of triples

- $\mathsf{Init}=\{(a,v_a^{0},0)\}_a$, one per address;
- $\mathsf{WS}=\{(a_s,v'_s,s)\}_s$, the triples written;
- $\mathsf{RS}=\{(a_s,v_s,t_s)\}_s$, the triples reported by the reads;
- $\mathsf{Final}=\{(a,v_a^{\mathrm{fin}},t_a^{\mathrm{fin}})\}_a$, one per address.

The checker **accepts** when $t_s<s$ for every step $s$ and $\mathsf{Init}+\mathsf{WS}=\mathsf{RS}+\mathsf{Final}$ as multisets, sums counting multiplicities. With $T = 0$ the condition is $\mathsf{Init}=\mathsf{Final}$. Equivalently, every triple occurs as many times in $\mathsf{Init}$ and $\mathsf{WS}$ together as in $\mathsf{RS}$ and $\mathsf{Final}$ together.

## Remarks

The source's claims beyond the statement above. When each write is instead dated one after the counter its own read reports, a per-cell counter, then for a read-only memory [the checker still certifies that every read returns the cell's initial value](read-only-values.md) (Lasso, "Detour: Offline memory checking", Claim 2), while for read/write memory [such counters do not suffice](local-counters-do-not-certify-writes.md): "an attacker can potentially answer reads “out of order”, meaning answering a read at time i with a value that won’t be written until time j > i" (Jolt, Appendix B.3).

## Sources

- Manuel Blum, Will Evans, Peter Gemmell, Sampath Kannan, Moni Naor, "Checking the Correctness of Memories", Algorithmica (1994).
- Arasu Arun, Srinath Setty, Justin Thaler, "Jolt: SNARKs for Virtual Machines via Lookups", EUROCRYPT (2024), IACR ePrint 2023/1217, Section 3.2 (write timestamps are the current step counter; read timestamps are checked to be smaller) and Appendix B.3 (incrementing counts by one does not suffice for read/write memory).
- Srinath Setty, "Spartan: Efficient and General-Purpose zkSNARKs without Trusted Setup", CRYPTO (2020), IACR ePrint 2019/550.
- Srinath Setty, Justin Thaler, Riad Wahby, "Unlocking the Lookup Singularity with Lasso", EUROCRYPT (2024), IACR ePrint 2023/1216, "Detour: Offline memory checking", Claim 2 and footnote 15 (per-cell counters for read-only memory, as in Spark).
