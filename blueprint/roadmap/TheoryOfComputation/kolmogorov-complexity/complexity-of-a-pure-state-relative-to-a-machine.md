# Complexity of a pure state relative to a machine

This page defines how many bits a fixed quantum Turing machine needs to describe a pure quantum state. The description is a classical program plus the code length that redescribes the target state from the state that the program computes.

Fix quantum Turing machines with one primitive rotation (cosine $3/5$, sine $4/5$) and a read-only, left-to-right program tape, so that halting programs form a prefix-free set. For a machine $Q$, a classical program $p$ and an auxiliary input $y$, $Q(p,y)$ is the pure state left on the output tape at halting, unentangled with the rest of the configuration. Here $\langle z\mid x\rangle$ is the inner product of the pure states $|z\rangle$ and $|x\rangle$, and $\log$ is the binary logarithm.

**Definition.** The (self-delimiting) complexity of a pure state $|x\rangle$ given $y$ is
$$
K_Q(|x\rangle\mid y)=\min_{p}\{\,l(p)+\lceil-\log|\langle z\mid x\rangle|^{2}\rceil : Q(p,y)=|z\rangle\,\},
$$
where $l(p)$ is the length of $p$; the minimizing $|z\rangle$ is the *directly computed part* and the logarithmic term the *approximation part*.

## Expansion

The approximation part is the Shannon–Fano code length of $|x\rangle$ in a basis containing $|x\rangle$, given $|z\rangle$: measuring $|z\rangle$ in that basis yields $|x\rangle$ with probability $|\langle z|x\rangle|^{2}$. Gács's alternative uses a universal semi-density matrix instead.

## Depends on

- [Kolmogorov complexity](k.md)

## Proof depends on

None.

## Sources

- Paul M. B. Vitányi, "Quantum Kolmogorov Complexity Based on Classical Descriptions", *IEEE Transactions on Information Theory*, 2001, https://doi.org/10.1109/18.945258; numbering from arXiv:quant-ph/0102108v2 (Definition 2, Section 'Classical Descriptions of Pure Quantum States').
