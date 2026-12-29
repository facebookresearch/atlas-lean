# Pool Smoother

The scalar Rauch–Tung–Striebel recursion at time $i$ with $k$ later blocks, in original
frequency units. For pool size $N$, switch parameter $r$, depths $d$ and fractions $y$, write
$m_i,V_i$ for the forward moments with $1/2$ restored to the mean. The terminal pair at
$i+k$ is the forward pair. For $A=1-2r$, $P=A^2 V_i+r(1-r)/N$ and $J=V_i A/P$, the backward
step from pair $(u,t)$ at $i+1$ returns $(m_i+J(u-A m_i-r),V_i+J^2(t-P))$. Division by zero
is zero. This defines the moment pair without asserting a conditional-law identity.
