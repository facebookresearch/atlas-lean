# p-value merging functions merge arbitrarily dependent p-variables

**p-value merging functions merge arbitrarily dependent p-variables** (Vovk and Wang 2020,
Section 2). Let $F : [0, 1]^K \to \mathbb{R}$ be a merging function and let
$P_1, \dots, P_K : \Omega \to [0, 1]$ be p-variables on one probability space
$(\Omega, \mu)$, with arbitrary dependence: each $P_k$ is almost everywhere measurable and
$\mu(P_k \le t) \le t$ for every $t \in [0, 1]$. Then $F(P_1, \dots, P_K)$ is a p-variable:
$\mu(F(P_1, \dots, P_K) \le t) \le t$ for every $t \in [0, 1]$.

On $\Omega \times [0, 1]$, with $\Theta$ uniform on $[0, 1]$ and independent of
$P_1, \dots, P_K$, the distributional transform
$U_k = \mu(P_k < P_k(\omega)) + \Theta \cdot \mu(P_k = P_k(\omega))$ is uniform on $[0, 1]$
(`MathlibExt.Probability.hasLaw_distribTransform`) and
$U_k \le \mu(P_k \le P_k(\omega)) \le P_k(\omega)$; as $F$ is increasing,
$F(U_1, \dots, U_K) \le F(P_1, \dots, P_K)$.
