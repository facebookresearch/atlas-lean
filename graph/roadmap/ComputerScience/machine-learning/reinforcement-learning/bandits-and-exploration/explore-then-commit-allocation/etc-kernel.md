# Kernels of the explore-then-commit policy

Let $k \ge 1$, $m \ge 0$ and $t \ge 0$ be
integers. The kernel $\pi_{t+1}$ of the explore-then-commit policy with parameter $m$ (`etc`) maps
every history $h$ of $t$ rounds to the Dirac measure at the arm that explore-then-commit with
parameter $m$ chooses after $h$ (`etcArm`).

In Lean, rounds are counted from $0$, and `(etc m).kernel t` is the source's $\pi_{t+1}$. Being
`Kernel.deterministic (etcArm m) _`, it is the kernel to which
`Bandit.rewardStackLaw_eq_map_detRun` and `Bandit.integral_canonicalLaw_eq_integral_detRun`
apply.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, doi:10.1017/9781108571401; read in the authors' online edition <https://tor-lattimore.com/downloads/book/book.pdf>, whose page numbers are given: Section 6.1, Algorithm 1, p. 92 (defines a deterministic choice of each arm); the source does not state the policy as a sequence of kernels.
