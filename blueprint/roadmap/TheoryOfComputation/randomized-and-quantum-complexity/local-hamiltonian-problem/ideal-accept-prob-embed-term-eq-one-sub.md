# Ideal POVM test of a 2-local Hamiltonian instance

For $n$ qubits, a nonempty list
$h_0, \dots, h_{m-1}$ of 2-local terms with embeddings $\tilde h_j$ into $n$ qubits, and a unit
vector $\psi$, the acceptance weight of the ideal test on $(\tilde h_0, \dots, \tilde h_{m-1})$
is $1 - \operatorname{Re} \langle \psi, H \psi \rangle / m$, where $H$ is
`hamiltonian n terms`. The identity assumes no validity of the terms; the value is an
acceptance probability when $0 \le \tilde h_j \le 1$ for every $j$
(`idealAcceptProb_mem_Icc`).
