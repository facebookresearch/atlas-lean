# The Arora–Ge rounded-error sample law

Let $n$ be a positive integer, $q$ an odd prime, $u\in\mathbb F_q^n$ a fixed vector, and $\alpha>0$. Write $\sigma=\alpha q$. To draw from $Q(u,\Psi_\alpha)$, draw $a$ uniformly from $\mathbb F_q^n$ and independently draw a real $R$ from the centered normal law with standard deviation $\sigma$. Round $R$ to the nearest integer and reduce it modulo $q$; $\Psi_\alpha$ is the law of the resulting residue $\eta$. A draw from $Q(u,\Psi_\alpha)$ is the pair $(a,a\cdot u+\eta)$, with the second coordinate in $\mathbb F_q$. Successive draws use fresh independent randomness and the same $u$.

For an integer $d\ge0$ with $2d+1<q$, the bounded-error law $Q(u,\Psi_\alpha,d)$ is the same sampling law conditional on $|\eta|\le d$, where $\eta$ is represented by the integer between $-(q-1)/2$ and $(q-1)/2$. The conditioning retains the relative probabilities of the allowed residues; it does not replace the error by a uniform draw from the interval.

## Depends on

- [Rounded Gaussian](../small-and-sparse-secret-lwe/rounded-gaussian.md)

## Proof depends on

None.

## Sources

- S. Arora and R. Ge, “New Algorithms for Learning in Presence of Errors,” [*ICALP 2011*](https://doi.org/10.1007/978-3-642-22006-7_34); [author version](https://users.cs.duke.edu/~rongge/LPSN.pdf), §3, pp. 7–8, definitions of $Q(u,\Psi_\alpha)$ and $Q(u,\Psi_\alpha,d)$. The width convention here is the standard deviation specified in the prose.
