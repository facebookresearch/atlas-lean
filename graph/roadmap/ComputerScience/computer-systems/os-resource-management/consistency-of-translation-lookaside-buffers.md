# Consistency of translation lookaside buffers under shootdown

Consider [paged address translation](paged-address-translation.md) on a machine with $n$ cores and pages of $2^{\mathit{bits}}$ bytes. Each address-space identifier $\mathit{asid}$ has its own linear page table. Each core runs one address-space identifier and has a *translation lookaside buffer* (TLB): a partial map from tags $(\mathit{asid}, \mathit{vpn})$ to mappings (a frame number and permissions). A core translates an address through its entries tagged with its running identifier:
- a hit checks the cached permissions and returns the cached frame with the address's offset, or a protection fault;
- a miss walks the running identifier's page table and, when the walk succeeds, caches the mapping it returns.

The machine moves by three kinds of step:
1. **Translation.** One core translates one address as above.
2. **Shootdown.** The page-table entry of one page $\mathit{vpn}$ of one identifier $\mathit{asid}$ may change and, in the same step, the entry tagged $(\mathit{asid}, \mathit{vpn})$ is removed from every core's TLB; nothing else changes.
3. **Context switch.** One core switches to an address-space identifier and either flushes its TLB or keeps all its entries; nothing else changes.

**Theorem.** In every state reachable by such steps from a state whose TLBs are all empty, every entry in every core's TLB [agrees with](agrees-with.md) the page table of its tag's identifier: its mapping is the mapping of that page's table entry, and that entry is valid and present. Consequently, on every core, translating any address for any access through the TLB gives the same outcome as walking the running identifier's page table: the same fault, or the walked frame with the address's offset.

## Remarks

R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*, chapter 19, Section 19.5, state (paraphrased) that a TLB holding the entries of two processes without address-space identifiers, with virtual page 10 mapped to frame 100 for one process and to frame 170 for the other, cannot tell which entry belongs to which process.

The source's claims beyond the statement above. Black, Rashid, Golub, Hill and Baron, Section 3: "it is necessary to stall remote processors during updates of physical maps"; Section 4: "Invoking a shootdown guarantees that any inconsistent TLB entries caused by this operation will not be used after the operation completes."

## Sources

- R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*, version 1.10, Arpaci-Dusseau Books, chapter 19 "Paging: Faster Translations (TLBs)", <https://pages.cs.wisc.edu/~remzi/OSTEP/vm-tlbs.pdf>: the TLB as a cache of virtual-to-physical translations with valid and protection bits, TLB miss handling by walking the page table, and Section 19.5 (context switches: flushing the TLB when the page-table base register changes, or address space identifiers, with the example of virtual page 10 mapped to frames 100 and 170). The book does not state the shootdown discipline or the invariant.
- D. L. Black, R. F. Rashid, D. B. Golub, C. R. Hill and R. V. Baron, "Translation lookaside buffer consistency: a software approach", *Proceedings of the Third International Conference on Architectural Support for Programming Languages and Operating Systems (ASPLOS III)*, ACM, 1989, pp. 113–122, <https://doi.org/10.1145/70082.68193>: Section 3 (the TLB consistency problem) and Section 4 (the shootdown solution).
