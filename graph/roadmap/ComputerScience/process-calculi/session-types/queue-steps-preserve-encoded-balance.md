# Queue-machine steps preserve balancing of the encoding

Fix a queue machine $M$ and distinct participants for its encoding. Let $(q,w)$ and $(q',w')$ be configurations of $M$ with $(q,w)\to_M(q',w')$. If $\mathsf{G}_q\parallel\widehat w$ is balanced, then $\mathsf{G}_{q'}\parallel\widehat{w'}$ is balanced.

## Depends on

- [Queue machines](queue-machine.md)
- [Encoding queue-machine configurations as deconfined global types with queues](queue-machine-global-type-encoding.md)
- [Balanced type configurations of deconfined global types](balanced-global-type-configurations.md)

## Proof depends on

None.

## Sources

- Francesco Dagnino, Paola Giannini and Mariangiola Dezani-Ciancaglini, "Deconfined Global Types for Asynchronous Sessions", Logical Methods in Computer Science 19(1), Article 3 (2023), doi:10.46298/lmcs-19(1:3)2023, arXiv:2111.11984v6, Lemma 5.5, p. 3:30.
