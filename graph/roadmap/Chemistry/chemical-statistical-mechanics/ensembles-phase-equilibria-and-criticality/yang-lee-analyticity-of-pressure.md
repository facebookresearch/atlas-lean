# Yang-Lee Theorem on Analyticity of the Pressure

If the grand partition functions of a sequence of growing volumes have no zeros in a fixed complex domain that meets the positive fugacity axis, the finite-volume pressures converge to an analytic limit there. So a phase transition can occur only at a positive fugacity approached by partition-function zeros.

Let $(V_n)_{n \ge 1}$ be positive reals with $V_n \to \infty$, let $C > 0$, and let each $P_n$ be a nonzero polynomial with nonnegative real coefficients and $\deg P_n \le C V_n$. Assume there is a nonempty open interval $I \subset (0,\infty)$ such that for every $z \in I$ the real limit

$$
p(z) = \lim_{n \to \infty} \frac{1}{V_n} \log P_n(z)
$$

exists. Let $D \subset \mathbb{C}$ be a simply connected domain with $D \cap I \neq \emptyset$, and suppose there is $n_0$ such that $P_n(z) \neq 0$ for all $z \in D$ and all $n \ge n_0$. Fix $z_0 \in D \cap I$, let $J$ be the connected component of $D \cap (0,\infty)$ containing $z_0$, and for $n \ge n_0$ let $p_n = V_n^{-1} \log P_n$, where $\log P_n$ is the holomorphic branch on $D$ that is real at $z_0$. Then:

1. $p_n$ converges uniformly on compact subsets of $D$ to a holomorphic function $\tilde p$ on $D$, and every derivative $p_n^{(k)}$ converges uniformly on compact subsets of $D$ to $\tilde p^{(k)}$;
2. for every $z \in J$ the real limit $\lim_{n} V_n^{-1} \log P_n(z)$ exists and equals $\tilde p(z)$, so this limit is real-analytic on $J$, and $\tilde p = p$ on $J \cap I$.

Application to lattice gases: let $\Phi$ be a real translation-invariant interaction on finite subsets of $\mathbb{Z}^d$ with $\sum_{A \ni 0} |\Phi(A)| < \infty$, let $\Lambda_L = \{0, \dots, L-1\}^d$, $H_{\Lambda}(\eta) = \sum_{A \subset \Lambda} \Phi(A) \prod_{x \in A} \eta_x$ for $\eta \in \{0,1\}^{\Lambda}$, $\beta > 0$, and

$$
\Xi_{\Lambda}(z) = \sum_{\eta \in \{0,1\}^{\Lambda}} z^{N(\eta)} e^{-\beta H_{\Lambda}(\eta)}, \qquad N(\eta) = \sum_{x \in \Lambda} \eta_x .
$$

The pressure $p(z) = \lim_{L} |\Lambda_L|^{-1} \log \Xi_{\Lambda_L}(z)$ exists for all $z > 0$, and $\Xi_{\Lambda_L}$ has nonnegative coefficients and degree $|\Lambda_L|$. Hence, if $p$ is not real-analytic at some $z^\ast > 0$, then for every $\varepsilon > 0$ there are infinitely many $L$ such that $\Xi_{\Lambda_L}$ has a zero in the disk $|z - z^\ast| < \varepsilon$.

## Context

This is the founding result of the Lee-Yang picture of phase transitions: thermodynamic singularities of a lattice gas or fluid arise only where complex zeros of the grand partition function pinch the positive real axis in the infinite-volume limit. It is the analytic engine behind later zero-free theorems such as the Lee-Yang circle theorem and the Heilmann-Lieb theorem for monomer-dimer systems.

## Depends on

None.

## Proof depends on

None.

## Expansion

For $r \in I$ and $z \in \mathbb{C}$, nonnegativity of the coefficients gives $|P_n(z)| \le P_n(|z|) \le \max(1, |z|/r)^{C V_n} P_n(r)$, so $\operatorname{Re} p_n \le p_n(r) + C \log^{+}(|z|/r)$ is bounded above uniformly in $n$ on compact sets. Harnack's inequality for the nonnegative harmonic functions $M - \operatorname{Re} p_n$, combined with the convergence of $p_n(z_0)$, then bounds $|\operatorname{Re} p_n|$ locally uniformly, and the Borel-Caratheodory lemma with $\operatorname{Im} p_n(z_0) = 0$ bounds $|p_n|$ locally uniformly. On $J$ the polynomial $P_n$ is positive, so the continuous function $\operatorname{Im} \log P_n$ takes values in $2\pi\mathbb{Z}$ and vanishes identically on $J$; thus $p_n$ is the real logarithm there and converges on $J \cap I$, a set with accumulation points in $D$. Vitali's convergence theorem gives locally uniform convergence on $D$, Weierstrass' theorem gives convergence of derivatives, and the lattice-gas corollary follows by applying the theorem on small disks around $z^\ast$. Prerequisites are the Vitali-Porter theorem, Harnack's inequality, the Borel-Caratheodory lemma, and the existence of the thermodynamic limit of the lattice-gas pressure for absolutely summable interactions.

## Sources

- [C. N. Yang and T. D. Lee, Statistical theory of equations of state and phase transitions. I. Theory of condensation, Phys. Rev. 87 (1952) 404-409](https://doi.org/10.1103/PhysRev.87.404)
