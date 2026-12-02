# Oblivious RAM and oblivious simulation

An oblivious RAM is a randomized machine whose sequence of memory addresses, as a probability distribution, reveals nothing about its input beyond its running time; an oblivious simulation runs an arbitrary program on such a machine.

A RAM is modelled as a CPU interacting with a memory by messages $(i, a, v)$ of an instruction, an address and a value; the CPU has a constant number of registers, each able to hold a memory address. The **access pattern** $A(y)$ of a deterministic RAM on input $y$ is the sequence $(a_1, a_2, \dots)$ of addresses in the messages its CPU sends. A *probabilistic RAM* has a CPU with oracle access to a function $f$; its access pattern $\tilde A(y)$ is the random variable equal to the access pattern on input $y$ with oracle $f$, for $f$ chosen uniformly at random.

- A probabilistic RAM is an **oblivious RAM** if, for every two inputs $y_1$ and $y_2$ such that $|\tilde A(y_1)|$ and $|\tilde A(y_2)|$ are identically distributed, $\tilde A(y_1)$ and $\tilde A(y_2)$ are identically distributed.
- A probabilistic RAM $R'$ **obliviously simulates** a RAM $R$ if (1) for every input $y$ and every oracle $f$, the output of $R'$ on $y$ with oracle $f$ equals the output of $R$ on $y$; (2) $R'$ is oblivious; and (3) the distribution of the running time of $R'$ on $y$ is determined by the running time of $R$ on $y$.

So in an oblivious simulation the distribution of the access pattern depends only on the running time of the simulated program. For a function $g : \mathbb{N} \to \mathbb{N}$, the simulation has **overhead at most $g$** if for every input $y$ the expected running time of $R'$ on $y$ is at most $g(T) \cdot T$, where $T$ is the running time of $R$ on $y$.

Example: reading and rewriting every one of the $m$ memory cells, in a fixed order, at each virtual access gives a deterministic oblivious simulation of $t$ steps in $t \cdot m$ steps, an overhead of $m$.

A computational variant compares request sequences instead of inputs. For a sequence $\vec y$ of read and write requests, let $A(\vec y)$ be the resulting sequence of storage accesses; the construction is secure if for any two request sequences $\vec y$ and $\vec z$ of the same length, $A(\vec y)$ and $A(\vec z)$ are computationally indistinguishable to anyone but the client, and it returns data consistent with $\vec y$ except with probability negligible in $|\vec y|$. Neither definition concerns when or how often requests are made.

## Depends on

None.

## Proof depends on

None.

## Sources

- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996](https://doi.org/10.1145/233551.233553): Section 2.1.1 (the CPU and memory as interacting machines; a constant number of CPU registers), Section 1.2 (the scanning simulation with overhead $m$) and Section 2.3, Definitions 16–20 (access pattern, access pattern of a probabilistic RAM, oblivious RAM, oblivious simulation, overhead of oblivious simulations)
- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996, authors' copy — readable copy](https://web.cs.ucla.edu/~rafail/PUBLIC/09JACM.pdf)
- [E. Stefanov, M. van Dijk, E. Shi, T.-H. H. Chan, C. Fletcher, L. Ren, X. Yu and S. Devadas, "Path ORAM: an extremely simple oblivious RAM protocol", *Journal of the ACM* 65(4):1–26, 2018](https://doi.org/10.1145/3177872): the security definition for oblivious RAM (security for request sequences of equal length; correctness up to negligible failure; request timing excluded), Definition 1 in Section 2 of the full version below
- [E. Stefanov, M. van Dijk, E. Shi, T.-H. H. Chan, C. Fletcher, L. Ren, X. Yu and S. Devadas, "Path ORAM: an extremely simple oblivious RAM protocol", full version of the journal paper, arXiv:1202.5150v3, 2014 — readable copy](https://arxiv.org/abs/1202.5150v3)
