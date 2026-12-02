# Ideal POVM acceptance identity

Let $m > 0$, let $H_0, \dots, H_{m-1}$ be matrices on
$n$ qubits with $H = \sum_j H_j$, and let $\psi$ be a unit vector. Choosing $j$ uniformly at
random, measuring $\{H_j, 1 - H_j\}$ on $\psi$ and accepting on the outcome $1 - H_j$ accepts
with probability $1 - \operatorname{Re} \langle \psi, H \psi \rangle / m$; the quadratic form is
real when $H$ is Hermitian. The identity uses only $m > 0$ and $\|\psi\| = 1$; the hypotheses
$0 \le H_j \le 1$ of the local Hamiltonian problem make each $\{H_j, 1 - H_j\}$ a POVM and the
value a probability (`idealAcceptProb_mem_Icc`).
