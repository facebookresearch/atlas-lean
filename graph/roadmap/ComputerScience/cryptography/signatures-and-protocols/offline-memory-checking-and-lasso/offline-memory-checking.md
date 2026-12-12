# Offline memory checking with timestamps

Consider a memory whose cells are indexed by a finite set of addresses, initialized to values $v_a^{0}$, and an execution of $T \ge 0$ steps in which step $s\in\{1,\dots,T\}$ reads address $a_s$ and then writes a value $v'_s$ back to the same address. In *offline memory checking* each stored entry is a triple (address, value, timestamp), and the write timestamp is the step number $s$ itself, a trusted, strictly increasing global counter rather than a value chosen by the prover. Each read reports a triple $(a_s, v_s, t_s)$, and the final snapshot reports a triple $(a, v_a^{\mathrm{fin}}, t_a^{\mathrm{fin}})$ for every address $a$, whether or not it was accessed. Define the multisets of triples

- $\mathsf{Init}=\{(a,v_a^{0},0)\}_a$, one per address;
- $\mathsf{WS}=\{(a_s,v'_s,s)\}_s$, the triples written;
- $\mathsf{RS}=\{(a_s,v_s,t_s)\}_s$, the triples reported by the reads;
- $\mathsf{Final}=\{(a,v_a^{\mathrm{fin}},t_a^{\mathrm{fin}})\}_a$, one per address.

The checker **accepts** when $t_s<s$ for every step $s$ and $\mathsf{Init}+\mathsf{WS}=\mathsf{RS}+\mathsf{Final}$ as multisets, sums counting multiplicities. With $T = 0$ the condition is $\mathsf{Init}=\mathsf{Final}$. Equivalently, every triple occurs as many times in $\mathsf{Init}$ and $\mathsf{WS}$ together as in $\mathsf{RS}$ and $\mathsf{Final}$ together.

## Remarks

The source's claims beyond the statement above have pages of their own. When each write is instead dated one after the timestamp its own read reports, the checker [does not change when the read and write pairs are permuted](accepts-local-reindex.md), so it forgets the order of the steps. For a read-only memory, where every step writes back the value it read, that local checker [still certifies that every read and every final entry carries the cell's initial value](read-only-values.md); for read/write memory it [accepts a trace whose first read reports a value never written before it, which the global checker rejects](local-counters-do-not-certify-writes.md).

## Sources

- Manuel Blum, Will Evans, Peter Gemmell, Sampath Kannan, Moni Naor, "Checking the Correctness of Memories", Algorithmica (1994).
- Arasu Arun, Srinath Setty, Justin Thaler, "Jolt: SNARKs for Virtual Machines via Lookups", EUROCRYPT (2024), IACR ePrint 2023/1217, Section 3.2 (write timestamps are the current step counter; read timestamps are checked to be smaller) and Appendix B.
- Srinath Setty, "Spartan: Efficient and General-Purpose zkSNARKs without Trusted Setup", CRYPTO (2020), IACR ePrint 2019/550.
