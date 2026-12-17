# Hayat’s endpoint condition for weighted boundary feedback

Let $L>0$ and let $n\ge 1$ be an integer. For each $1\le i\le n$, let $\Lambda_i:[0,L]\to\mathbb R$ be a continuous, nowhere-zero characteristic speed, and let $P_i\in C^1([0,L];(0,\infty))$. Set $d_i=L$ if $\Lambda_i$ is positive and $d_i=0$ if it is negative. For a continuous profile $v:[0,L]\to\mathbb R^n$, the outgoing and incoming trace vectors are $(v_i(d_i))_{i=1}^n$ and $(v_i(L-d_i))_{i=1}^n$, respectively. Let $G$ be a $C^1$ map from a neighborhood of $0$ in $\mathbb R^n$ to $\mathbb R^n$, with $G(0)=0$, prescribing the incoming vector as a function of the outgoing vector. Set $K=DG(0)$. The weights and feedback satisfy the weighted endpoint condition if there is a diagonal matrix $\Delta=\operatorname{diag}(\delta_1,\dots,\delta_n)$ with all $\delta_i>0$ such that

$$
\|\Delta K\Delta^{-1}\|_\infty^2<\frac{\min_{1\le i\le n} P_i(d_i)/\delta_i^2}{\max_{1\le i\le n} P_i(L-d_i)/\delta_i^2},
$$

where $\|H\|_\infty=\max_{1\le i\le n}\sum_{j=1}^n |H_{ij}|$ for a real $n\times n$ matrix $H$.

## Depends on

- [Linear diagonal hyperbolic system and boundary dissipativity invariants ρ₁ and ρ∞](linear-hyperbolic-system-boundary-coupling-matrix.md)

## Proof depends on

None.

## Sources

- A. Hayat, "Boundary stability of 1-D nonlinear inhomogeneous hyperbolic systems for the C¹ norm", SIAM Journal on Control and Optimization 57 (2019), 3603–3638, doi:10.1137/17M1150803; arXiv:1801.02353v2, equation (1.10) and Section 4, equations (4.49)–(4.51).
