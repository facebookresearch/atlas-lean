# Diverging queue-machine configurations encode to balanced configurations

Fix a queue machine $M$ and distinct participants for its encoding. If a configuration $(q,w)$ begins an infinite sequence of machine steps $(q_i,w_i)\to_M(q_{i+1},w_{i+1})$ for every $i\in\{0,1,2,\ldots\}$, with $(q_0,w_0)=(q,w)$, then its encoding $\mathsf{G}_q\parallel\widehat w$ is balanced.

## Depends on

- [Queue machines](queue-machine.md)
- [Encoding queue-machine configurations as deconfined global types with queues](queue-machine-global-type-encoding.md)
- [Balanced type configurations of deconfined global types](balanced-global-type-configurations.md)

## Proof depends on

None.

## Sources

- Francesco Dagnino, Paola Giannini and Mariangiola Dezani-Ciancaglini, "Deconfined Global Types for Asynchronous Sessions", Logical Methods in Computer Science 19(1), Article 3 (2023), doi:10.46298/lmcs-19(1:3)2023, arXiv:2111.11984v6, Lemma 5.4, p. 3:29.
