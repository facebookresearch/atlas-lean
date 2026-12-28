# Store propagation gives a memory order for x86-TSO runs

Take a finite run of the x86-TSO abstract machine with a finite set of threads, a specified initial value at each shared address, and initially empty store buffers and a free global lock. Allow only loads, stores, and MFENCE as thread operations; internal propagation steps may occur between them. If any stores are still buffered at the end, extend the run by propagating them in each buffer's first-in, first-out order, with no further thread operations. Treat each operation occurrence as distinct. Let $<_p$ order the occurrences within each thread by execution, leaving occurrences in different threads incomparable. Order the occurrences by the positions of their steps in the extended run, using the propagation step for a store and the execution step for a load or MFENCE. The resulting strict total order $<_m$ preserves $<_p$ on load–load, load–store, and store–store pairs and on all pairs consisting of an MFENCE and a load or store, in either direction. For a load $l$ at address $a$, its returned value is the value written by the $<_m$-greatest store to $a$ among the stores $s$ with $s <_m l$ or $s <_p l$. If there is no such store, the load returns the initial value at $a$.

## Depends on

- [The x86-TSO abstract machine](../../weak-memory-models/the-x86-tso-abstract-machine.md)
- [x86-TSO storage state](../../weak-memory-models/state.md)

## Proof depends on

None.

## Sources

- P. Sewell, S. Sarkar, S. Owens, F. Zappa Nardelli and M. O. Myreen, "x86-TSO: A Rigorous and Usable Programmer's Model for x86 Multiprocessors", Communications of the ACM 53(7):89–97, 2010, final version of May 17, 2010, Section 3.1, rules 1–5, <https://www.cl.cam.ac.uk/~pes20/weakmemory/cacm.pdf>.
- A. Linden and P. Wolper, "A Verification-Based Approach to Memory Fence Insertion in Relaxed Memory Systems", SPIN 2011, LNCS 6823, Springer, 2011, Section 2, TSO constraints 1–4, Table 2 and the operational rules, and Section 4, proof of Lemma 1, <https://orbi.uliege.be/bitstream/2268/91581/1/LW%20SPIN2011.pdf>.
