# MFENCE separation of stores from later loads ensures sequential consistency

Consider a finite set of distinct load, store, and MFENCE occurrences assigned to threads, with a specified initial value at each address. Each load has an address and a returned value; each store has an address and a written value. Let the strict program order $<_p$ order occurrences within each thread by execution and leave different threads incomparable. Suppose a strict total order $<_m$ on all occurrences satisfies the following constraints. First, it preserves $<_p$ on load–load, load–store, and store–store pairs. Second, a load $l$ at address $a$ returns the value written by the $<_m$-greatest store in $\{s \mid s \text{ stores to } a,\ s <_m l \text{ or } s <_p l\}$, or the initial value at $a$ if this set is empty. Third, each MFENCE follows in $<_m$ every load or store that precedes it in $<_p$ and precedes in $<_m$ every load or store that follows it in $<_p$. If for every store $s$ and load $l$ with $s <_p l$ there is an MFENCE $f$ with $s <_p f <_p l$, then $<_m$ restricted to loads and stores is sequentially consistent: it preserves $<_p$ on all such pairs, and each load returns the value of the last store to its address before it in $<_m$, or the initial value at that address if no store precedes it.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Linden and P. Wolper, "A Verification-Based Approach to Memory Fence Insertion in Relaxed Memory Systems", SPIN 2011, LNCS 6823, Springer, 2011, Section 2, TSO constraints 1–4, and Section 4, Lemma 1 and its proof, <https://orbi.uliege.be/bitstream/2268/91581/1/LW%20SPIN2011.pdf>.
