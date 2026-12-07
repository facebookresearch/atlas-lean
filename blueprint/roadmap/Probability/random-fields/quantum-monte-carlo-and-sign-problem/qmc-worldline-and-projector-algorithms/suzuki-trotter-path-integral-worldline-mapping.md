# Suzuki–Trotter path-integral QMC worldline mapping

Inserting $M$ resolutions of the identity into the Trotterized imaginary-time operator $\bigl(e^{-(\beta/M)H_K} \cdots e^{-(\beta/M)H_1}\bigr)^M$ maps a $d$-dimensional quantum lattice partition function onto a classical $(d+1)$-dimensional worldline ensemble.

Let $\mathcal{H}$ be the finite-dimensional Hilbert space of a quantum spin system on a $d$-dimensional spatial lattice ($d \ge 1$) with fixed orthonormal computational basis $\mathcal{B} = \{|z\rangle : z \in \Omega\}$, let $H = \sum_{a=1}^K H_a$ be a finite sum of Hermitian operators on $\mathcal{H}$, and fix $\beta > 0$. For every integer $M \ge 1$ (the **Trotter number**), define the $M$-slice **path-integral worldline partition sum** over periodic configuration sequences $\mathbf{z} = (z_1, \dots, z_{KM}) \in \Omega^{KM}$ (with $z_{KM+1} := z_1$) by

$$
Z_M(\beta) := \operatorname{Tr}\!\left[\left(\prod_{a=K}^{1} e^{-\frac{\beta}{M} H_a}\right)^M\right] = \sum_{z_1, \dots, z_{KM} \in \Omega} \prod_{k=0}^{M-1} \prod_{a=1}^K \langle z_{kK + a + 1} | e^{-\frac{\beta}{M} H_a} | z_{kK + a} \rangle.
$$

Then $Z_M(\beta) \to Z(\beta) = \operatorname{Tr}(e^{-\beta H})$ as $M \to \infty$. Whenever every slice matrix element $\langle z' | e^{-(\beta/M) H_a} | z \rangle$ is real and nonnegative, each worldline $\mathbf{z}$ carries a nonnegative Boltzmann weight $w_M(\mathbf{z}) \ge 0$, defining a classical $(d+1)$-dimensional probability distribution $p_M(\mathbf{z}) = w_M(\mathbf{z}) / Z_M(\beta)$.

## Proof sketch

By the multi-term Lie–Trotter product formula in the finite-dimensional Banach algebra $\mathcal{L}(\mathcal{H})$, $\bigl(\prod_{a=K}^1 e^{-(\beta/M) H_a}\bigr)^M \to e^{-\beta H}$ in operator norm as $M \to \infty$. Continuity of the trace yields $Z_M(\beta) \to Z(\beta)$, and inserting $\sum_{z \in \Omega} |z\rangle\langle z| = I$ between consecutive right-to-left factors produces the stated worldline sum.

## Depends on

- [Finite-dimensional quantum partition function and thermal expectations](quantum-partition-function-and-thermal-expectations.md)
- [Trotter product formula](../../../../Analysis/operator-algebras/exponential-limits-and-the-lie-trotter-formula/tendsto-trotter-product.md)

## Proof depends on

- [Finite-dimensional quantum partition function and thermal expectations](quantum-partition-function-and-thermal-expectations.md)
- [Trotter product formula](../../../../Analysis/operator-algebras/exponential-limits-and-the-lie-trotter-formula/tendsto-trotter-product.md)

## Sources

- M. Suzuki, *Relationship between $d$-dimensional quantal spin systems and $(d+1)$-dimensional Ising systems: Equivalence, critical exponents and systematic approximants of the partition function and spin correlations*, Progress of Theoretical Physics 56(5) (1976), 1454–1469, Theorem 1 and §2, [DOI:10.1143/PTP.56.1454](https://doi.org/10.1143/PTP.56.1454).
