# Invariance of quantum Kolmogorov complexity

This page asks whether the complexity of pure quantum states depends on the choice of quantum Turing machine. It asks whether one machine can serve as a reference for all others.

Fix quantum Turing machines with one primitive rotation (cosine $3/5$, sine $4/5$) and a read-only, left-to-right program tape, so that halting programs form a prefix-free set. There are countably many such machines, in a standard enumeration $Q_1,Q_2,\ldots$. For a machine $Q$, a classical program $p$ and an auxiliary input $y$, $Q(p,y)$ is the pure state left on the output tape at halting. The complexity of a pure state $|x\rangle$ given $y$ is
$$
K_Q(|x\rangle\mid y)=\min_{p}\{\,l(p)+\lceil-\log|\langle z\mid x\rangle|^{2}\rceil : Q(p,y)=|z\rangle\,\},
$$
where $l(p)$ is the length of $p$. A machine $U$ in the enumeration is *universal* when, for every machine $Q$, there is a self-delimiting index $i_Q$ with $U(i_Q p,y)=Q(p,y)$ for all $p$ and $y$.

**Theorem (Invariance).** For the machines above, there is a universal machine $U$ such that for every $Q$ there is a constant $c_Q$ with $K_U(|x\rangle\mid y)\le K_Q(|x\rangle\mid y)+c_Q$ for all $|x\rangle$ and $y$.

## Expansion

Keeping descriptions classical makes the count of descriptions countable, which is what gives invariance.

## Depends on

- [Complexity of a pure state relative to a machine](complexity-of-a-pure-state-relative-to-a-machine.md)

## Proof depends on

None.

## Sources

- Paul M. B. Vitányi, "Quantum Kolmogorov Complexity Based on Classical Descriptions", *IEEE Transactions on Information Theory*, 2001, https://doi.org/10.1109/18.945258; numbering from arXiv:quant-ph/0102108v2 (Theorem 1 (Invariance), Section 'Classical Descriptions of Pure Quantum States').
