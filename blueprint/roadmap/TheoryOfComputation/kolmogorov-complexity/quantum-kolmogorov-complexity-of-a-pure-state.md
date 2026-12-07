# Quantum Kolmogorov complexity of a pure state

This page fixes a reference quantum Turing machine. It uses that machine to define the quantum Kolmogorov complexity of a pure state, both conditional on an auxiliary input and unconditional.

For a quantum Turing machine $Q$ with one primitive rotation (cosine $3/5$, sine $4/5$) and a prefix-free set of halting classical programs, $K_Q(|x\rangle\mid y)$ is the complexity of a pure state $|x\rangle$ given an auxiliary input $y$. It is the minimum of $l(p)+\lceil-\log|\langle z\mid x\rangle|^{2}\rceil$ over classical programs $p$ with $Q(p,y)=|z\rangle$, where $l(p)$ is the length of $p$. By invariance, there is a universal machine $U$ such that for every $Q$ there is a constant $c_Q$ with $K_U(|x\rangle\mid y)\le K_Q(|x\rangle\mid y)+c_Q$ for all $|x\rangle$ and $y$. Here $\epsilon$ is the empty auxiliary input.

**Definition.** Let $U$ be a universal machine as in the invariance theorem. Fixing such a reference machine defines the quantum Kolmogorov complexity $K(|x\rangle\mid y)=K_U(|x\rangle\mid y)$ and $K(|x\rangle)=K_U(|x\rangle\mid\epsilon)$.

## Expansion

$K$ is not computable, though it can be approximated from above when the projection onto $|x\rangle$ can be measured repeatedly.

## Depends on

- [Complexity of a pure state relative to a machine](complexity-of-a-pure-state-relative-to-a-machine.md)
- [Invariance of quantum Kolmogorov complexity](invariance-of-quantum-kolmogorov-complexity.md)

## Proof depends on

None.

## Sources

- Paul M. B. Vitányi, "Quantum Kolmogorov Complexity Based on Classical Descriptions", *IEEE Transactions on Information Theory*, 2001, https://doi.org/10.1109/18.945258; numbering from arXiv:quant-ph/0102108v2 (Definition 3).
