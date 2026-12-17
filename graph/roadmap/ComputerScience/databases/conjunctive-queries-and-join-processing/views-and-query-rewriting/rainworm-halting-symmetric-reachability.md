# Symmetric reachability for a halting rainworm

Let a rainworm machine have disjoint finite tape and state alphabets. Partition the tape alphabet into $A_0$, $A_1$, and $\{\alpha,\beta_0,\beta_1,\gamma_0,\gamma_1,\omega_0\}$, and the state alphabet into $L_0,L_1,R_0,R_1,J_0,J_1$ and $\{\eta_{11},\eta_0,\eta_1\}$. The distinguished symbols in each displayed set are distinct. For $i\in\{0,1\}$, let $b_i,\ell_i,r_i,j_i$ range over $A_i,L_i,R_i,J_i$, respectively. The instruction set $\Delta$ is any subset of the following rules, with at most one right-hand side for each left-hand side:

$$
\begin{aligned}
\eta_{11}&\to\gamma_1\eta_0, & \eta_0&\to b_0\eta_1, & \eta_1&\to\ell_1\omega_0,\\
b_i\ell_{1-i}&\to\ell_i b_{1-i}, & \gamma_i\ell_{1-i}&\to\beta_i j_{1-i},\\
j_i b_{1-i}&\to\gamma_i r_{1-i}, & r_i b_{1-i}&\to b_i r_{1-i},\\
r_1\omega_0&\to b_1\eta_0.&&
\end{aligned}
$$

A step $w\to_\Delta v$ replaces one contiguous occurrence of an instruction’s left-hand side in $w$ by its right-hand side, leaving the prefix and suffix unchanged. Write $\to_\Delta^*$ for zero or more forward steps and $\sim_\Delta$ for the least equivalence relation on finite words over the two alphabets that contains $\to_\Delta$.

Suppose $\alpha\eta_{11}\to_\Delta^*u$ and no instruction applies to $u$. Then every finite word $w$ over these alphabets satisfies $w\sim_\Delta\alpha\eta_{11}$ if and only if $w\to_\Delta^*u$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Tomasz Gogacz and Jerzy Marcinkowski, "Red Spider Meets a Rainworm: Conjunctive Query Finite Determinacy Is Undecidable", Proceedings of the 35th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2016), pp. 121–134, doi:10.1145/2902251.2902288; arXiv:1512.01681v1, Section VIII-A (instruction forms) and Section VIII-B, Lemma 23(1).
