# File-system crash consistency and capability isolation

Write-ahead journaling and copy-on-write tree updates preserve atomic file-system invariants across power failures under disk write-reordering models, while capability-based microkernels enforce spatial and information-flow isolation between protection domains.

## Expansion

Break into block-device crash models with buffered/reordered writes and barriers, journaling and shadow-paging crash recovery invariants, and capability-system authority confinement and refinement as in seL4.

## Sources

- Remzi H. Arpaci-Dusseau and Andrea C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*, Arpaci-Dusseau Books, 2018.
- Gerwin Klein et al., Comprehensive formal verification of an OS microkernel, *ACM Transactions on Computer Systems* 32(1), 2014, Article 2.
