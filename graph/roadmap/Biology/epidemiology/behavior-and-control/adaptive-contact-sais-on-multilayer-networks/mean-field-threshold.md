# Mean-field threshold of adaptive-contact SAIS as a nonlinear Perron–Frobenius eigenvalue

Let $W_S$ and $W_A$ be nonnegative real contact matrices on a finite set of at least
two nodes, not necessarily symmetric. Assume the two-layer network is M-connected:
start with singleton groups, link $J$ to $I$ when some $i$ in $I$ has a positive entry
in row $i$ from a node in $J$ in each matrix, and repeatedly group the strongly
connected components and apply the same link rule. One of the resulting graphs must
be strongly connected.

Let $\beta>0$, $\delta>0$ and $\kappa\ge 0$ be the infection, recovery and alerting
rates. Write $\tau=\beta/\delta$ and $\bar\kappa=\kappa/\beta$. A state consists of
infection and alert probability vectors $p,q$ with $p_i,q_i\ge 0$ and $p_i+q_i\le 1$
at each node. At equilibrium both of the following right-hand sides vanish:

$$\dot p_i=-\delta p_i+\beta(1-p_i-q_i)(W_Sp)_i+\beta q_i(W_Ap)_i.$$



$$\dot q_i=\kappa(1-p_i-q_i)(W_Sp)_i-\beta q_i(W_Ap)_i.$$

For $a>0$ define $F_a$ on nonnegative vectors by

$$F_a(z)_i=\frac{(W_Az)_i(W_Sz)_i}{a(W_Sz)_i+(W_Az)_i}.$$

The value is $0$ when the denominator vanishes, which happens exactly when both
matrix-vector entries vanish. Set $F_0(z)=W_Sz$ and write $F=F_{\bar\kappa}$. Then:

1. At every equilibrium, either $p=0$ or every $p_i$ is positive. In the positive case,
   $p_i/(1-p_i)=\tau(\bar\kappa+1) F(p)_i$ for every $i$.
2. $F$ maps the nonnegative cone into itself and is concave and positively homogeneous
   of degree one there. There is a unique positive unit vector $z$ and a unique real
   eigenvalue $\mu$ with $F(z)=\mu z$; moreover $\mu>0$. Unit norm here is Euclidean.
3. There is a unique real $\tau_c$ for which $z'=\tau_c(\bar\kappa+1) F(z')$ has a
   strictly positive solution $z'$. If $\tau\lt \tau_c$, every equilibrium has $p=0$.
   If $\tau>\tau_c$, an equilibrium exists with every $p_i>0$.
4. For each $c>0$ and positive Euclidean unit vector $z_0$, the iteration
   $z_{j+1}=(F(z_j)+c z_j)/\|F(z_j)+c z_j\|_2$ converges to $z$.
5. If $\kappa=0$, then $W_Sz=\mu z$ and every complex eigenvalue of $W_S$ has modulus
   at most $\mu$.
6. The matrix $W_A$ has a positive eigenvalue $r$ with a positive eigenvector, and
   every complex eigenvalue of $W_A$ has modulus at most $r$. For every $\varepsilon>0$
   there is $K\ge 0$ such that, whenever $a\ge K$ and $F_a(z')=\mu' z'$ for a positive
   vector $z'$, the distance from $1/((a+1)\mu')$ to $1/r$ is less than $\varepsilon$.

## Sources

- F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact Adaption During Epidemics: A Multilayer Network Formulation Approach", IEEE Transactions on Network Science and Engineering 6(1) (2019), pp. 16–30, Definition 5, Eqs. (2)–(4) and (8)–(10), Lemmas 4 and 5, Theorem 6, Corollary 1 and §5.2. Section 5.1 distinguishes zero infection at every equilibrium below the threshold from the existence of an equilibrium with strictly positive infection probabilities above it. The spectral limits use the threshold from Eq. (8), which does not include the shift in the iteration from Corollary 1.
